all: main.pdf

main.pdf: main.tex macros.tex refs.bib $(wildcard sections/*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

clean:
	latexmk -C
	rm -f main.bbl arxiv.tar.gz

ARXIV_FILES = main.tex macros.tex main.bbl $(wildcard sections/*.tex)

arxiv.tar.gz: main.pdf
	tar -czf $@ $(ARXIV_FILES)

arxiv: arxiv.tar.gz

.PHONY: all clean arxiv
