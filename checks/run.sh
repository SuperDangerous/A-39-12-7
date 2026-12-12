#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p work
sed '/^int main(/,$d' ../cert/census.cpp > work/census_part.h
"${CXX:-c++}" -std=c++20 -O3 -Iwork link.cpp -o work/link
work/link types
"${CXX:-c++}" -std=c++20 -O3 factors.cpp -o work/factors
work/factors types
python3 grid_sat.py
sh external.sh
