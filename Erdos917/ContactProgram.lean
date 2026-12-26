import Erdos917.MarkedProgram

/-!
# Quadratic conditions for private witnesses and the common color

The first two extra bounds use the union of neighborhoods of the
triple common set. Three bounds follow from a degree calculation
on the retained cover and three from charging witnesses on both
sides of a cover. The last one uses a single deletion coloring
for the first two shores.
-/

namespace Erdos917.Slots
noncomputable section

def neighborhoodBounds : List Quad :=
  [balance-X 4 * (X 0-2 • weight-(coverAt 0+coverAt 1+coverAt 2)+X 4-X 3),
   balance-X 4 * (2 • X 4+(inactive 0+inactive 1+inactive 2)-X 3)]

def degreeRow (i : ℕ) : Quad :=
  2 • excess i - need i + coverAt i * costAt i

def jointRow (i : ℕ) : Quad :=
  excess i - need i + coverAt i * (sizeAt i + inactive i - coverAt i)

def radius (i : ℕ) := sizeAt i - inactive i
def allowance (i j k : ℕ) :=
  X 0 + X 4 - X 3 - (weight-X 5) - coverAt i - coverAt j - 2 • overlapAt k

def sharedRow (i j k h : ℕ) : Quad :=
  6 • balance - X 4 * (6 • allowance i j k - 2 • radius k - 4 • costAt h) +
    (X 4 + radius k - costAt h) * (X 4 + radius k - costAt h)

def contactRows : Rows where
  lines := markedRows.lines
  bounds := markedRows.bounds ++ neighborhoodBounds ++
    [degreeRow 0,degreeRow 1,degreeRow 2,jointRow 0,jointRow 1,jointRow 2,sharedRow 0 1 2 1]

end
end Erdos917.Slots
