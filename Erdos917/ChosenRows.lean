import Erdos917.ShoreProgram

/-!
# Polynomial constraints for a minimum-sum triangle

The first parameter encodes the proposed gap in thousandths.
The slope list is used for the unmatched-vertex inequalities.
-/

namespace Erdos917.Slots.Selected
noncomputable section

def price (k : ℕ) : Lin := 1000 • sumCosts - k • X 0

def sideLines (k i : ℕ) : List Lin :=
  localLines i ++ [800 • X 0 - 1000 • (X 4 + sizeAt i) - price k]

def surplus (i l : ℕ) : Quad :=
  excess i - coverAt i * (2 • X 0 - sumCosts - costAt i - costAt l)

def observer (i l r : ℕ) : Quad :=
  (2*r) • (coverAt i * (2 • coverAt i + (costAt i-sizeAt i)) + excess i - need i) +
    (r*r) • (coverAt i * coverAt i) + (costAt i-sizeAt i) * (costAt i-sizeAt i) +
    4 • surplus i l

def sideRows (slopes : List ℕ) (i j l : ℕ) : List Quad :=
  localBounds i j ++
    [surplus i l, excess i + coverAt i * (sizeAt i + inactive i - coverAt i) - need i,
      2 • excess i - need i + coverAt i * costAt i] ++
    slopes.map (observer i l)

def room (k : ℕ) : Quad :=
  1000 • (A 0 - (excess 0 + excess 1 + excess 2) -
    (X 4 * X 3 + (sizeAt 0 * X 1 + sizeAt 1 * X 2 + sizeAt 2 * X 3))) -
    (weight-X 5) * price k

def initial (k : ℕ) (slopes : List ℕ) : Rows where
  lines := [X 0,1000 • X 1-price k,X 2-X 1,X 3-X 2,X 4,X 5] ++
    sideLines k 0 ++ sideLines k 1 ++ sideLines k 2
  bounds := [room k, 7 • room k - 1000 • (X 4 * (12 • X 0 - 7 • sumCosts - 4 • X 5 - 7 • X 3)),
    room k - 1000 • (X 4 * (2 • X 4 + (inactive 0 + inactive 1 + inactive 2) - X 3)),
    room k - 1000 • (X 4 * (X 0 - 2 • weight - (coverAt 0 + coverAt 1 + coverAt 2) +
      X 4 - X 3))] ++
    sideRows slopes 0 1 1 ++ sideRows slopes 1 2 0 ++ sideRows slopes 2 0 0

end
end Erdos917.Slots.Selected
