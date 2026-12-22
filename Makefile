PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra

.PHONY: check paper reproduce formal comparator

check:
	$(PYTHON) scripts/learner.py
	$(PYTHON) scripts/verify.py
	$(PYTHON) scripts/rank.py
	$(PYTHON) scripts/independent.py
	$(PYTHON) scripts/returns.py
	$(PYTHON) scripts/transfer.py
	$(PYTHON) scripts/tables.py
	$(PYTHON) scripts/paper.py

formal:
	$(PYTHON) scripts/check_sync.py
	lake build
	lake env lean scripts/Audit.lean

comparator:
	lake env lake comparator --config=Palomar/comparator.json

paper:
	mkdir -p build/paper
	tectonic --outdir build/paper docs/paper/main.tex

build/simulate: experiments/simulate.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) $< -o $@

reproduce: build/simulate
	head -n 1 experiments/simulation.csv > build/reproduced.csv
	for seed in 7241 7242 7243; do build/simulate $$seed 5000000 20000000 >> build/reproduced.csv || exit 1; done
	for seed in 7241 7242 7243; do build/simulate $$seed 0 100000000 >> build/reproduced.csv || exit 1; done
	diff -u experiments/simulation.csv build/reproduced.csv

.PHONY: production production-test

production-test:
	mkdir -p build
	$(CXX) $(CXXFLAGS) experiments/production/test.cpp -o build/test-policies
	build/test-policies
	$(PYTHON) experiments/production/run.py --summary-only

production: production-test
	$(PYTHON) experiments/production/run.py
