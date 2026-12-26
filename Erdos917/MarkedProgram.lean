import Erdos917.ShoreProgram

/-!
# Four additional quadratic inequalities from marked deletions

The first comes from a common neighbor and the other three from
matched edges. The three greedy costs are in increasing order.
-/

namespace Erdos917.Slots
noncomputable section

def markedGap (i j : ℕ) : Lin :=
  2 • X 0 - sumCosts - costAt i - costAt j

def markedRows : Rows where
  lines := initial.lines
  bounds := initial.bounds ++
    [balance - X 4 * markedGap 0 2,
     excess 0 - coverAt 0 * markedGap 0 1,
     excess 1 - coverAt 1 * markedGap 1 0,
     excess 2 - coverAt 2 * markedGap 2 0]

end
end Erdos917.Slots
