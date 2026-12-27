import Erdos917.LinkRobust

/-!
# Successive choices of disjoint induced matchings with specified endpoint sets
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B S : Finset V} {t m : ℕ}

theorem Secure.exact_size (h : Secure G S t m) (few : B.card ≤ t) :
    ∃ f g : Fin (m+1) → V, InducedMatching G f g ∧
      (∀ j, f j ∈ S) ∧ ∀ j, f j ∉ B ∧ g j ∉ B := by
  obtain ⟨i,large,f,g,p,mem,off⟩ := h.matching few
  let e := Fin.castLE (show m+1 ≤ i from large)
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (fun x : Fin i => x.val) eq)
  exact ⟨f ∘ e,g ∘ e,⟨fun x y => p.left _ _,fun x y => p.right _ _,
    fun x y => (p.cross (e x) (e y)).trans inj.eq_iff⟩,fun j => mem (e j),fun j => off (e j)⟩

/-- For each list entry S, choose an induced matching of m+1 edges with
one endpoint of each edge in S. All chosen vertices are added to B before
the next choice. Edges between different matchings are allowed. -/
def Schedule (G : SimpleGraph V) (m : ℕ) (B : Finset V) : List (Finset V) → Prop
  | [] => True
  | S :: tail => ∃ f g : Fin (m+1) → V, InducedMatching G f g ∧
      (∀ j, f j ∈ S) ∧ (∀ j, f j ∉ B ∧ g j ∉ B) ∧
      Schedule G m ((B ∪ univ.image f) ∪ univ.image g) tail

theorem schedule_aux (sets : List (Finset V))
    (all : ∀ S ∈ sets, Secure G S t m)
    (budget : B.card + 2*(m+1)*sets.length ≤ t + 2*(m+1)) :
    Schedule G m B sets := by
  induction sets generalizing B with
  | nil => trivial
  | cons S sets ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one] at budget
    have few : B.card ≤ t := by omega
    obtain ⟨f,g,p,mem,off⟩ := (all S List.mem_cons_self).exact_size few
    refine ⟨f,g,p,mem,off,ih (fun T ht => all T (List.mem_cons_of_mem _ ht)) ?_⟩
    have len (h : Fin (m+1) → V) : (univ.image h).card ≤ m+1 := by
      simpa only [card_univ,Fintype.card_fin] using (card_image_le (f:=h) (s:=univ))
    have b := card_union_le (B ∪ univ.image f) (univ.image g)
    have a := card_union_le B (univ.image f)
    have c := len f
    have d := len g
    omega

end Erdos917.Avoiding
