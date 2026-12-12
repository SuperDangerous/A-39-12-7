"""One SAT instance per trace orbit. No outside point partitions or clique search."""
from itertools import combinations as choose, permutations
from pathlib import Path
import subprocess, tempfile, shutil, os
base = Path(__file__).resolve().parent
def inputs():
    for name in ['tri5','trifull']:
        for line in (base/name).read_text().splitlines():
            L = list(map(int,line.split()))
            if name=='trifull':
                singles,L=L[:3],L[3:]
                grid=[(5*i+singles[i],) for i in range(3)]
            else:
                singles=[5]*3
                grid=[()]
            for k,(i,j) in enumerate(choose(range(3),2)):
                for a in range(5):
                    if a!=singles[i]:
                        grid.append((5*i+a,5*j+L[5*k+a]))
            for i in range(15,len(L),3):
                grid.append((L[i],5+L[i+1],10+L[i+2]))
            yield grid

def orbit(grid):
    assert len(grid)==31
    assert all(sum(a in b for b in grid)==5 for a in range(15))
    for a,b in choose(range(15),2):
        assert sum(a in t and b in t for t in grid)==int(a//5!=b//5 and a%5!=b%5)
    for r in permutations(range(3)):
        for c in permutations(range(5)):
            img=[1<<(5*r[i//5]+c[i%5]) for i in range(15)]
            yield tuple(sorted(sum(img[x] for x in t) for t in grid))

def formula(grid):
    # x(i,j) says outside point j belongs to the line with trace i.
    def x(i,j):return 7*i+j+1
    cnf=[]
    for i,t in enumerate(grid):
        vs=[x(i,j) for j in range(7)]
        k=4-len(t)
        cnf.extend([[-v for v in group] for group in choose(vs,k+1)])
        cnf.extend([list(group) for group in choose(vs,8-k)])
    for a in range(15):
        for j in range(7):
            vs=[x(i,j) for i,t in enumerate(grid) if a in t]
            cnf.append(vs)
            cnf.extend([[-p,-q] for p,q in choose(vs,2)])
    # Two distinct lines cannot contain the same pair of outside points.
    for i,h in choose(range(31),2):
        for j,k in choose(range(7),2):
            cnf.append([-x(i,j),-x(i,k),-x(h,j),-x(h,k)])
    # Order the seven interchangeable outside names by their unique line
    # through grid point 0, whose incident lines partition them.
    j=0
    for i,t in enumerate(grid):
        if 0 in t:
            for _ in range(4-len(t)):
                cnf.append([x(i,j)])
                j+=1
    assert j==7
    return cnf

def verify(cnf,path):
    # Pure reverse unit propagation with explicit LRAT hints. Reject any
    # RAT step, stale reference, nonunit hint or unproved empty clause.
    db=dict(enumerate(cnf,1))
    steps=0
    for line in path.read_text().splitlines():
        toks=line.split()
        key=int(toks[0])
        if toks[1]=='d':
            for n in toks[2:-1]:db.pop(int(n),None)
            continue
        row=list(map(int,toks[1:]))
        z=row.index(0)
        clause=row[:z]
        assert key not in db and row[-1]==0
        false=set(clause)
        conflict=False
        for n in row[z+1:-1]:
            assert n>0 and n in db
            rest=set(db[n])-false
            if len(rest)==0:
                conflict=True
                break
            assert len(rest)==1,(key,n,rest)
            false.add(-next(iter(rest)))
        assert conflict
        steps+=1
        db[key]=clause
        if not clause:return steps
    raise ValueError('no refutation')

def main():
    if not __debug__: raise RuntimeError('run without -O')
    solver=os.environ.get('CADICAL') or shutil.which('cadical') or 'cadical'
    seen=set()
    steps=0
    with tempfile.TemporaryDirectory() as td:
        path=Path(td)/'problem.cnf'
        proof=Path(td)/'proof.lrat'
        for i,grid in enumerate(inputs(),1):
            o=set(orbit(grid))
            assert not seen.intersection(o)
            seen.update(o)
            cnf=formula(grid)
            path.write_text(f'p cnf 217 {len(cnf)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cnf))
            proof.write_text('')
            p=subprocess.run([solver,'--plain','--lrat','--no-binary','--check','-q',str(path),str(proof)],capture_output=True,text=True)
            if p.returncode!=20:raise RuntimeError(p.stdout+p.stderr)
            steps+=verify(cnf,proof)
            if i%20==0:print(i,len(seen),steps,flush=True)
    assert i==141 and len(seen)==76032
    print(f'{len(seen)} labelled projections, {i} disjoint orbits, {i} UNSAT, {steps} RUP steps checked.')
if __name__=='__main__':main()
