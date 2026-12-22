export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: pdf figure test
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build misere.tex
	cp build/misere.pdf paper/misere.pdf
figure:
	cd code && python3 figure.py
test:
	cd code && python3 rule.py --test 34
