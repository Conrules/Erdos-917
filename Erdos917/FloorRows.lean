import Erdos917.ShoreProgram

/-!
# Polynomial inequalities for a triangle at a prescribed floor

All entries use integer coefficients. The form price encodes
one thousand times the floor S - 0.711 N.
-/

namespace Erdos917.Slots.Floor
noncomputable section

def price : Lin := 1000 • sumCosts - 711 • X 0

def sideLines (i : ℕ) : List Lin :=
  localLines i ++ [4000 • X 0 - 5000 • (X 4 + sizeAt i) - 5 • price]

def sideRows (i j k : ℕ) : List Quad :=
  localBounds i j ++
  [1000 • excess i - coverAt i *
    (1000 • (2 • X 0 - sumCosts + costAt i - costAt k) - 2 • price),
   1000 • (excess i + coverAt i * (2 • sizeAt i - coverAt i) - missing i -
     missing ((i+2)%3) - X 4 * inactive i - (sizeAt i - inactive i) * (sizeAt i - inactive i)) -
     sizeAt i * (1000 • sizeAt i - price)]

def room : Quad :=
  1000 • (A 0 - (excess 0 + excess 1 + excess 2)) - X 0 * price

def initial : Rows where
  lines := [X 0,1000 • X 1-price,X 2-X 1,X 3-X 2,X 4,X 5] ++
    sideLines 0 ++ sideLines 1 ++ sideLines 2
  bounds := [room - X 4 *
      (1000 • (X 0 - 2 • weight - (coverAt 0 + coverAt 1 + coverAt 2) + X 4) - price),
    room - X 4 * (1000 • (2 • X 4 + (inactive 0 + inactive 1 + inactive 2)) - price)] ++
    sideRows 0 1 1 ++ sideRows 1 2 0 ++ sideRows 2 0 0

end
end Erdos917.Slots.Floor