CXX      := g++
CXXFLAGS := -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp
PYTHON   := python3
PDFLATEX := pdflatex

BIN_DIR     := bin
SRC_DIR     := src
RESULTS_DIR := results
PAPER_DIR   := paper
PAPER_BASE  := green60_squares_sumsets

SEARCH_BIN  := $(BIN_DIR)/square_sumset_search
EVAL_BIN    := $(BIN_DIR)/sumset_eval
HILBERT_BIN := $(BIN_DIR)/hilbert_cube_search

.PHONY: all search sat-verify benchmark hilbert test paper clean

all: $(SEARCH_BIN) $(EVAL_BIN) $(HILBERT_BIN) paper

$(BIN_DIR) $(RESULTS_DIR):
	mkdir -p $@

$(SEARCH_BIN): $(SRC_DIR)/square_sumset_search.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) $< -o $@

$(EVAL_BIN): $(SRC_DIR)/sumset_eval.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) $< -o $@

$(HILBERT_BIN): $(SRC_DIR)/hilbert_cube_search.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) $< -o $@

search: $(SEARCH_BIN) | $(RESULTS_DIR)
	./$(SEARCH_BIN)

sat-verify: | $(RESULTS_DIR)
	$(PYTHON) $(SRC_DIR)/sat_small_sumset.py --run-suite

benchmark: $(EVAL_BIN) | $(RESULTS_DIR)
	$(PYTHON) $(SRC_DIR)/benchmark_constructions.py

hilbert: $(HILBERT_BIN) | $(RESULTS_DIR)
	./$(HILBERT_BIN)

test:
	$(PYTHON) -m unittest discover -s tests -v

paper:
	cd $(PAPER_DIR) && $(PDFLATEX) -interaction=nonstopmode -halt-on-error $(PAPER_BASE).tex
	cd $(PAPER_DIR) && $(PDFLATEX) -interaction=nonstopmode -halt-on-error $(PAPER_BASE).tex
	cd $(PAPER_DIR) && $(PDFLATEX) -interaction=nonstopmode -halt-on-error $(PAPER_BASE).tex

clean:
	rm -rf $(BIN_DIR)
	rm -f $(PAPER_DIR)/*.aux $(PAPER_DIR)/*.log $(PAPER_DIR)/*.out \
	      $(PAPER_DIR)/*.toc $(PAPER_DIR)/*.fls $(PAPER_DIR)/*.fdb_latexmk \
	      $(PAPER_DIR)/*.synctex.gz $(PAPER_DIR)/*.bbl $(PAPER_DIR)/*.blg
