import Erdos917.GridCore

/-!
# Triangles with three large fibers

Use the full product of the three parts after removing the two spare
vertices. Each pair occurs in at least as many triangles as the size of
the part in the remaining position. Both of the first two degrees are
at least the size of the last part.
-/

namespace Erdos917.Triple
open SimpleGraph Finset

variable {n : ℕ} {A I : Type} {G : SimpleGraph (Fin n)}
    (T : Triple G A (Option I))

def tri (i j : I) (a : A) : (Fin n × Fin n) × Fin n :=
  ((T.x (some i),T.y (some j)),T.z a)

variable [Fintype A] [Fintype I]

def triangles : Finset ((Fin n × Fin n) × Fin n) :=
  univ.image fun v : (I × I) × A => T.tri v.1.1 v.1.2 v.2

theorem mem_triangles (i j : I) (a : A) : T.tri i j a ∈ T.triangles :=
  mem_image.mpr ⟨((i,j),a),mem_univ _,rfl⟩

theorem from_triangle {t} (ht : t ∈ T.triangles) : ∃ i j a, t = T.tri i j a := by
  obtain ⟨⟨⟨i,j⟩,a⟩,_,rfl⟩ := mem_image.mp ht
  exact ⟨i,j,a,rfl⟩

theorem triangles_nonempty [Nonempty I] [Nonempty A] : T.triangles.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_,T.mem_triangles i i a⟩

private theorem into_set {B D : Type} [Fintype B] (S : Finset D) (f : B → D)
    (inj : Function.Injective f) (mem : ∀ x, f x ∈ S) : Fintype.card B ≤ S.card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun x => (⟨f x,mem x⟩ : S)) fun _ _ h =>
    inj (congrArg Subtype.val h)

theorem fibers (t) (ht : t ∈ T.triangles) :
    Fintype.card A ≤ (T.triangles.filter fun u => u.1 = t.1).card ∧
    Fintype.card I ≤ (T.triangles.filter fun u => (u.1.1,u.2) = (t.1.1,t.2)).card ∧
    Fintype.card I ≤ (T.triangles.filter fun u => (u.1.2,u.2) = (t.1.2,t.2)).card := by
  obtain ⟨i,j,a,rfl⟩ := T.from_triangle ht
  refine ⟨into_set _ (T.tri i j) ?_ (fun d => mem_filter.mpr ⟨T.mem_triangles i j d,rfl⟩),
    into_set _ (fun v => T.tri i v a) ?_ (fun v => mem_filter.mpr ⟨T.mem_triangles i v a,rfl⟩),
    into_set _ (fun u => T.tri u j a) ?_ (fun u => mem_filter.mpr ⟨T.mem_triangles u j a,rfl⟩)⟩
  · exact fun _ _ h => T.zi (congrArg Prod.snd h)
  · exact fun _ _ h => Option.some.inj (T.yi (congrArg (fun z => z.1.2) h))
  · exact fun _ _ h => Option.some.inj (T.xi (congrArg (fun z => z.1.1) h))

theorem degrees [DecidableRel G.Adj] (t) (ht : t ∈ T.triangles) :
    Fintype.card A ≤ G.degree t.1.1 ∧ Fintype.card A ≤ G.degree t.1.2 := by
  obtain ⟨i,j,a,rfl⟩ := T.from_triangle ht
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact ⟨into_set _ T.z T.zi (fun b => (G.mem_neighborFinset _ _).mpr (T.xz _ b)),
    into_set _ T.z T.zi (fun b => (G.mem_neighborFinset _ _).mpr (T.yz _ b))⟩

end Erdos917.Triple
