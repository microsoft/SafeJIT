all: main.pdf

main.pdf: main.tex macros.tex refs.bib $(wildcard sections/*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

clean:
	latexmk -C
	rm -f main.bbl

.PHONY: all clean
