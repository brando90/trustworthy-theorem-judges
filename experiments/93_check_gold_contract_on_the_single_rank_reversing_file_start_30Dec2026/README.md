# Does the only single-file reversal leave a reference guarantee uncovered? (12-30-2026)

**As of 12-30-2026.** This experiment tests whether any implementation satisfying the model's character-duplication contract can violate the human reference postcondition. The [selection rule and proof requirements](PREREG.md) precede execution. See [results](results.md) and [checkpoint](CKPT_contract.md).

From this folder, run the following with Python 3.11 and a built Experiment 09 main rating packet. PACKET names the main_rating_task directory containing the pinned .lake/packages cache. The runner reads the hash-checked source files in the checkout and writes the assembled file only in a temporary directory.

~~~sh
python3 check_contract.py "$PACKET" --out /tmp/contract-check.json
python3 -m pytest -q test_exp93.py
~~~

The initial dependency query error and final warnings are recorded in [results](results.md). No scoring key is updated.
