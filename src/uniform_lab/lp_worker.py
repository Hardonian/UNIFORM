"""Confined HiGHS worker. External results are hints only."""

import importlib
import json
import sys

if __name__ == "__main__":
    solver = importlib.import_module("highspy").Highs()
    solver.setOptionValue("output_flag", False)
    solver.setOptionValue("threads", 1)
    if str(solver.readModel(sys.argv[1])).endswith("kError"):
        raise ValueError("invalid LP")
    solver.run()
    print(
        json.dumps(
            {
                "status": solver.modelStatusToString(solver.getModelStatus()),
                "proposal": list(map(str, solver.getSolution().col_value)),
            }
        )
    )
