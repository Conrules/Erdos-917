import Erdos917.ShareBudget

/-!
# Three bounds with the same two auxiliary variables

P and Q count the missing pairs to the third and second shores.
O records only the missing pairs between the first shore and the extra rows.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

structure SharedFlow (τ : ℕ)
    (n a c b d y v z X m D E H I J L M R O P Q p r : ℝ) : Prop where
  left : RowShare (a+(τ:ℝ)/1000*n-2*c-b) (D-m*(2*n-(c+b+d)-c-b)) n p
  right : RowShare (a+(τ:ℝ)/1000*n-2*c-b) H X r
  cross : y*X-O ≤ X*(m+p)+(y-m)*r
  floor : L ≤ Q
  need : z*(d+(y+X)+v-n)+E+J-M ≤ P
  row : P ≤ R+H+(X-r)*(c-(y+X)+m)+X*p+(X+z)*r
  total : P+Q ≤ D+H+(y+X)*(c-(y+X))+I+2*X*(m+p)+2*(y+X-m)*r

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {u H : ℝ} {m i q : ℕ}

set_option maxHeartbeats 1500000 in
theorem shared_local_flow (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (rate : TriangleRate F τ)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H) :
    ∃ p r : ℝ, SharedFlow τ (Fintype.card V+2) u (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H
      (shoreArcs F (shore F a b c)) (shoreArcs F (shore F c a b))
      (between F a b c) (between F b c a) (between F c a b)
      (holes F (shore F a b c) (singleView F b c a))
      (holes F (shore F c a b) (shore F a b c ∪ singleView F b c a))
      (holes F (shore F a b c ∪ singleView F b c a) (shore F b c a)) p r := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have keep : Disjoint (D ∪ (A ∪ X) ∪ B) {a,b} := by
    rw [Finset.disjoint_left]
    intro p hp hab
    simp only [mem_insert,mem_singleton] at hab
    rcases hab with rfl | rfl <;>
      simp only [D,A,X,B,mem_union,mem_shore,mem_singleView] at hp <;>
      simp_all only [t.ab,t.ab.symm,t.ac.symm,t.bc.symm,SimpleGraph.irrefl,
        not_true_eq_false,not_false_eq_true,ne_eq,or_false,and_false,false_and]
  have dw : Disjoint D (A ∪ X) := by
    simp only [D,A,X,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have db : Disjoint (D ∪ (A ∪ X)) B := by
    simp only [D,A,X,B,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have req := flow_demand F t.ab.ne keep dw db
    (fun x hx => ((mem_shore F).mp hx).2.2) (cost F 4 c)
  rw [card_union_of_disjoint dis,Nat.cast_add] at req
  have da : between F c a b = holes F D A := by
    unfold between A D
    rw [shore_swap F a c b]
  have db' : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  have common (x) (hx : x ∈ A ∪ X) : F.Adj b x := by
    rcases mem_union.mp hx with hx | hx
    · exact ((mem_shore F).mp hx).2.2.1
    exact (mem_singleView.mp hx).1
  have sub : A ∪ X ⊆ absent F a := by
    simp only [A,X,Finset.subset_iff,mem_union,mem_absent,mem_shore,mem_singleView]
    tauto
  have fit : ((A ∪ X).card : ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_right (by norm_num))
  have charge (x) (hx : x ∈ A ∪ X) (y) (hy : y ∈ A ∪ X) (xy : F.Adj x y) :
      u+(τ : ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b ≤
        cost F 4 x-cost F 4 a+(cost F 4 y-cost F 4 a) := by
    have triple : AnchorTriple F b x y := ⟨common _ hx,common _ hy,xy⟩
    linarith only [rate triple minimum]
  have ab : between F a b c = holes F A B := by
    unfold between A B
    rw [shore_swap F b a c]
  let T := u+(τ : ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b
  let U := extraCost F A (cost F 4 a)-m*pairPrice F a b c
  let e := fun x => cost F 4 x-cost F 4 a
  have one (x) (hx : x ∈ X) : RowPrice m (A.filter (F.Adj x)).card T (e x) U :=
    s.neighbor_price t crit scr rate minimum floor (common x (mem_union_right _ hx))
  have two (x) (hx : x ∈ X) : RowPrice 0 (X.filter (F.Adj x)).card T (e x) H := by
    have h := row_of_edges (z:=x) F X other (fun y hy xy =>
      charge y (mem_union_right _ hy) x (mem_union_right _ hx) xy.symm)
    exact fun t' ht a => (h t' ht a).trans budget
  have row (x) (hx : x ∈ X) : RowPrice m ((A ∪ X).filter (F.Adj x)).card T (e x) (U+H) := by
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      Nat.cast_add]
    exact (one x hx).add (two x hx)
  have pos : 0 ≤ U := sub_nonneg.mpr (s.marked t crit scr.toCoupled scr.le floor)
  have non (x) (hx : x ∈ X) : 0 ≤ e x := sub_nonneg.mpr (other x hx)
  have size (Z : Finset V) : (Z.card : ℝ) ≤ Fintype.card V+2 :=
    (Nat.cast_le.mpr (card_le_univ Z)).trans (le_add_of_nonneg_right (by norm_num))
  have sz : (m:ℝ) ≤ A.card := by
    have h := s.size
    unfold A
    exact_mod_cast show m ≤ (shore F a b c).card by omega
  obtain ⟨p,hp⟩ := rowShare_exists pos
    (show (0:ℝ) ≤ Fintype.card V+2 by positivity) T
  obtain ⟨r,hr⟩ := rowShare_exists ((sum_nonneg non).trans budget) (Nat.cast_nonneg X.card) T
  have cross := shared_cross F e (Nat.cast_nonneg _) sz (size A) non budget one pos hp hr
  rw [← cross_from_holes] at cross
  have inside := shared_self F e non budget two hr
  have out := shared_budget F dw db dis budget cross inside
  have bound := shared_demand F dw.symm fit other row pos budget (Nat.cast_nonneg _) (size D) hp hr
  rw [card_union_of_disjoint dis,Nat.cast_add] at bound
  rw [ab,db',da]
  refine ⟨p,r,hp,hr,cross,?_,?_,?_,out⟩
  · exact Nat.cast_le.mpr (holes_mono le_rfl (show A ⊆ A ∪ X from subset_union_left) (Subset.refl B))
  · exact sub_le_iff_le_add.mpr ((add_le_add le_rfl (shoreArcs_le F D)).trans req)
  change (holes F D (A ∪ X) : ℝ) ≤ _
  rw [holes_disjoint F D dis,holes_reverse F D X,Nat.cast_add]
  dsimp only [A,D,X] at bound ⊢
  linarith only [bound]

end Erdos917.Accounts
