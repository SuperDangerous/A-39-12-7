#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
export LEAN_PATH="$here/work"
mkdir -p work
cd ../lean
lean --version
for m in Packing Lower Bounds Sparse Exact Replay Grid; do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
done
cd "$LEAN_PATH"
cat > config.json <<'EOF'
{"export_file_path":"theorems.jsonl","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_to_stdout":true,"pp_declars":[],"print_success_message":true}
EOF
test_group () {
  echo "Exporting $*"
  leanexport "$@" > theorems.jsonl
  wc -l theorems.jsonl
  python3 - "$@" <<'PY'
import sys,json
s=json.load(open("config.json"))
s["pp_declars"]=sys.argv[sys.argv.index("--")+1:]
json.dump(s,open("selected.json","w"))
PY
  nanoda_bin selected.json
}
test_group Lower Bounds Sparse -- Teams.reduction Teams.lower Teams.upper22 Teams.upper21_if Teams.privateBit Teams.forcedSeven Teams.sparseReduction
test_group Replay -- Exact.sound Cycle.certificate
test_group Grid -- Grid.sound
