PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: hypergraph_coloring.pdf

hypergraph_coloring.pdf: hypergraph_coloring.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) hypergraph_coloring.aux hypergraph_coloring.log hypergraph_coloring.out hypergraph_coloring.toc hypergraph_coloring.fls hypergraph_coloring.fdb_latexmk hypergraph_coloring.synctex.gz
