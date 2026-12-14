module

public import Hilbert16.Interior.BaseInterval
public import Hilbert16.Interior.Projections

@[expose] public section

/-!
# From pointwise formulas to open interval branches

Only the endpoints of argument boxes and clock centers
need be removed. On every remaining interval, a formula
satisfying analytic identities on an accumulating subset
satisfies them throughout. Nonzero coordinate tests are
constant as well.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base

variable {α ι : Type} [Fintype ι] {ε : ℝ}

structure Label (α ι : Type) [Fintype ι] (ε : ℝ) where
  center : α → ℝ
  direction : Bool
  chart : Chart α ι ε

def Label.region (A : Label α ι ε) (p : α) := A.chart.base p (A.center p) A.direction

def Label.run (A : Label α ι ε) (p : α) := A.chart.branch p (A.center p) A.direction

def Rigid (R : α → ℝ → (ι → ℂ) → Prop) (p : α) (I : Set ℝ) :=
  ∀ f : ℝ → ι → ℂ, AnalyticOnNhd ℝ f I →
    (∀ i x, x ∈ I → ∀ y, y ∈ I → (f x i = 0 ↔ f y i = 0)) →
    ∀ x ∈ I, (∃ᶠ y in 𝓝[≠] x, R p y (f y)) → ∀ y ∈ I, R p y (f y)

structure Library (α ι : Type) [Fintype ι] (ε : ℝ) where
  size : ℕ
  label : Fin size → Label α ι ε
  bound : ℕ
  cuts : α → Finset ℝ
  card : ∀ p, (cuts p).card ≤ bound
  splits : ∀ i p, Projection.Splits (cuts p) ((label i).region p)

variable {R : α → ℝ → (ι → ℂ) → Prop}

def Library.covers (L : Library α ι ε) (R : α → ℝ → (ι → ℂ) → Prop) :=
  ∀ p x z, R p x z → x ∉ L.cuts p → ∃ i, x ∈ (L.label i).region p ∧ (L.label i).run p x = z

theorem Covered.library (h : Covered R ε) : ∃ L : Library α ι ε, L.covers R := by
  classical
  obtain ⟨C,hC,S,hS⟩ := h
  let T := ↥C × Bool × ↥S
  let k := Fintype.card T
  let e := Fintype.equivFin T
  let label : Fin k → Label α ι ε := fun i =>
    ⟨(e.symm i).1.val,(e.symm i).2.1,(e.symm i).2.2.val⟩
  let E (p i) := (label i).region p
  let edge (p i) : Finset ℝ := {sInf (E p i),sSup (E p i)}
  let B (p) := C.image (fun c => c p) ∪ Finset.univ.biUnion (edge p)
  have hb (p) : (B p).card ≤ C.card+k*2 := by
    refine (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le ?_)
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun _ _ => Finset.card_insert_le ..
      _ = _ := by simp
  have hs (i p) : Projection.Splits (B p) (E p i) := by
    have hh : Projection.Splits (edge p i) (E p i) := Projection.interval ((label i).chart.connected_base _ _ _)
    have he : edge p i ⊆ B p := fun _ hx =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)
    exact fun {I} hi hI => hh.mono he hi hI
  refine ⟨⟨k,label,_,B,hb,hs⟩,fun p x z hz hx => ?_⟩
  obtain ⟨c,hc,hn⟩ := Finset.exists_min_image C (fun c => |x-c p|) hC
  have hr : x ≠ c p := fun he => hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,hc,he.symm⟩))
  obtain ⟨A,hA,hu,hz⟩ := hS p x (c p) z hz hr hn
  obtain ⟨d,hd⟩ := side_exists hr
  let i := e (⟨c,hc⟩,d,⟨A,hA⟩)
  have he : label i = ⟨c,d,A⟩ := by simp [label,i]
  refine ⟨i,?_⟩
  change x ∈ (label i).region p ∧ (label i).run p x = z
  rw [he]
  change (0 < side d (c p) x ∧ A.args p (c p) (side d (c p) x) ∈ _) ∧
    A.formula p (c p) (side d (c p) x) = z
  refine ⟨⟨hd,?_⟩,?_⟩
  · rw [side_abs hd]; exact hu
  rw [side_abs hd]
  exact (funext hz).symm

variable {L : Library α ι ε} {p : α} {I : Set ℝ}

theorem Library.branch (he : ε ≤ 1) (h : L.covers R) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p) (hr : Rigid R p I)
    (ht : ∀ x ∈ I, ∃ z, R p x z) :
    ∃ i, I ⊆ (L.label i).region p ∧ ∀ x ∈ I, R p x ((L.label i).run p x) := by
  obtain ⟨x,hx⟩ := hn
  have hf : ∃ᶠ y in 𝓝[≠] x, ∃ i, y ∈ I ∧ y ∈ (L.label i).region p ∧ R p y ((L.label i).run p y) := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
    obtain ⟨z,hz⟩ := ht y hy
    obtain ⟨i,hi,rfl⟩ := h p y z hz (hs y hy)
    exact ⟨i,hy,hi,hz⟩
  obtain ⟨i,hi'⟩ := frequently_exists.mp hf
  obtain ⟨y,hy,hj,_⟩ := hi'.exists
  have hA : I ⊆ (L.label i).region p := fun t ht => (L.splits i p hi hs y hy t ht).mp hj
  refine ⟨i,hA,hr _ (fun _ h => (L.label i).chart.analytic_branch _ _ _ _ (hA h)) ?_ x hx
    (hi'.mono fun _ h => h.2.2)⟩
  exact fun j _ hu _ hv => ((L.label i).chart.branch_zero _ _ he _ (hA hu) j).trans
    ((L.label i).chart.branch_zero _ _ he _ (hA hv) j).symm

theorem Library.tracks (he : ε ≤ 1) (h : L.covers R) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p) {f : ℝ → ι → ℂ}
    (hf : AnalyticOnNhd ℝ f I) (ht : ∀ x ∈ I, R p x (f x)) :
    ∃ i, I ⊆ (L.label i).region p ∧ EqOn ((L.label i).run p) f I := by
  let R' := fun a x z => R a x z ∧ z = f x
  have hh : L.covers R' := fun _ _ _ h' => h _ _ _ h'.1
  have hr : Rigid R' p I := by
    intro g hg _ x hx h y hy
    have he := hg.eqOn_of_preconnected_of_frequently_eq hf hi.isPreconnected hx (h.mono fun _ h => h.2)
    exact ⟨(he hy).symm ▸ ht _ hy,he hy⟩
  obtain ⟨i,hi,hf⟩ := Library.branch he hh ho hi hn hs hr (fun x hx => ⟨f x,ht _ hx,rfl⟩)
  exact ⟨i,hi,fun _ h => (hf _ h).2⟩

end Hilbert16.Interior.Base
