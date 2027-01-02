#!/bin/sh
# Compile the paper: sh build.sh
# Prints only errors, undefined references and the number of pages.
cd "$(dirname "$0")" || exit 1
run() { pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null 2>&1; }
run || { grep -A6 '^!' main.log | head -40; exit 1; }
bibtex main | grep -iE 'error|warning' | head
run; run
for i in 1 2; do grep -q 'Rerun to get' main.log && run; done
grep -E 'undefined|multiply' main.log | sort -u | head -30
grep -E '^Output written' main.log
