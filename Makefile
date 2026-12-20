PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra

.PHONY: check paper reproduce formal

check:
	$(PYTHON) checks/learner.py
	$(PYTHON) checks/verify.py
	$(PYTHON) checks/rank.py
	$(PYTHON) checks/independent.py
	$(PYTHON) checks/returns.py
	$(PYTHON) checks/transfer.py
	$(PYTHON) checks/tables.py
	$(PYTHON) checks/paper.py

formal:
	lake build
	lake env lean checks/Audit.lean

paper:
	cd paper && tectonic main.tex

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
