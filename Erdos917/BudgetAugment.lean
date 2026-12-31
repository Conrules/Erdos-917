import Erdos917.BudgetPad

/-!
# Obtaining a prescribed matching size while retaining the required endpoints
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

theorem Demand.matching (h : Demand G R U n) (sub : K ⊆ R) (fix : Pairing G K U f) :
    ∃ X, K ⊆ X ∧ X ⊆ R ∧ n ≤ X.card ∧ ∃ g, Pairing G X U g := by
  let t := R.card-n
  obtain ⟨w,inj,ok⟩ := choose_injective R (Budget.options G U K t) Sum.inl
    (fun _ c => h.options fix c)
  let X := R.filter fun x => ∃ y, w x = Sum.inl y
  let g (x : V) := Sum.elim id (fun _ => x) (w x)
  let u (x : V) := Sum.elim (fun _ => (0 : ℕ)) id (w x)
  have inc : X ⊆ R := filter_subset _ _
  have left (x) (m : x ∈ X) : w x = Sum.inl (g x) := by
    obtain ⟨y,eq⟩ := (mem_filter.mp m).2
    simp [g,eq]
  have right (x) (m : x ∈ R \ X) : w x = Sum.inr (u x) := by
    obtain ⟨xr,no⟩ := mem_sdiff.mp m
    cases eq : w x with
    | inl y => exact (no (mem_filter.mpr ⟨xr,y,eq⟩)).elim
    | inr z => simp [u,eq]
  have real (x) (m : x ∈ X) := ok x (inc m)
  have bound (x) (m : x ∈ X) : g x ∈ U ∧ G.Adj x (g x) := by
    have e := real x m
    rw [left x m] at e
    exact real_option.mp e
  have spare (x) (m : x ∈ R \ X) : x ∉ K ∧ u x < t := by
    have e := ok x (mem_sdiff.mp m).1
    rw [right x m] at e
    exact extra_option.mp e
  refine ⟨X,?_,inc,?_,g,fun x m => (bound x m).1,fun x m => (bound x m).2,?_⟩
  · intro x hx
    by_contra no
    exact (spare x (mem_sdiff.mpr ⟨sub hx,no⟩)).1 hx
  · have size : (R \ X).card ≤ (range t).card := by
      apply card_le_card_of_injOn u
      · intro x m
        exact mem_range.mpr (spare x m).2
      · intro x hx y hy e
        apply inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
        rw [right _ hx,right _ hy,e]
    rw [card_range] at size
    have cap := h.cap
    have split := card_sdiff_add_card_eq_card inc
    unfold t at size
    omega
  · intro x hx y hy e
    apply inj (inc hx) (inc hy)
    rw [left _ hx,left _ hy,e]

theorem Demand.precise (h : Demand G R U n) (sub : K ⊆ R) (fix : Pairing G K U f)
    (enough : K.card ≤ n) :
    ∃ X, K ⊆ X ∧ X ⊆ R ∧ X.card = n ∧ ∃ g, Pairing G X U g := by
  obtain ⟨Y,ky,yr,ny,g,hit⟩ := h.matching sub fix
  obtain ⟨X,kx,xy,eq⟩ := exists_subsuperset_card_eq ky enough ny
  exact ⟨X,kx,Subset.trans xy yr,eq,g,hit.restrict xy⟩

theorem Demand.iff_exists :
    Demand G R U n ↔ ∃ X ⊆ R, X.card = n ∧ ∃ g, Pairing G X U g := by
  constructor
  · intro h
    have empty : Pairing G ∅ U id := by
      refine ⟨by simp,by simp,?_⟩
      exact fun _ _ _ _ e => e
    obtain ⟨X,_,xr,cnt,ok⟩ := h.precise (empty_subset _) empty (by simp)
    exact ⟨X,xr,cnt,ok⟩
  · rintro ⟨X,sub,eq,g,hit⟩
    exact hit.demand sub eq.ge

end Erdos917.Budget
