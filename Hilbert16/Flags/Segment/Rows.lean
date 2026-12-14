module

public import Hilbert16.Flags.Segment.Testing
public import Hilbert16.Flags.Segment.Piece

@[expose] public section

/-! Two jets through the current transition suffice. At the last
transition, keep the two ordinary determinations separate. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) {side : Bool} {v : ι → ℂ} {q : β → Point n (ι→ℂ)} {c : β → ℂ}
local notation "ℬ" => P.border p i side
local notation "U" => (height i ∘ P.point)
variable (he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (q x) (c x))

variable {r : ℕ} {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)} [l.NeBot] [m.NeBot]

include h ht hg hs hp he in
theorem TargetJets.along_rows (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S) (N : ℕ) :
    (∃ b,Response.Orders ℬ U b N c (fun x => D.root ∘ L.trialPoint bg v (q x))) ∧
    (∀ t ∈ D.support.set,Response.Orders ℬ U t N c (fun x => sidePiece i D t ∘ L.trialPoint bg v (q x))) := by
  have ho := h.overlap ht hg hs hp i side
  have hu := ho.large _ le_rfl
  let T := alongTrial hu bg q v c
  have hz : T.z =ᶠ[T.l] coord i ∘ T.point := he.fun_comp (coord i)
  have hc : HeightBound T P.place := (h.border_height ht hg hs hp i side).1
  have h₁ : Sampling L bg i T := h.along_sampling ht hg hu he ho le_rfl
  constructor
  · obtain ⟨S,hS⟩ := hf
    exact h₁.parent hz hc (h.along_frozen ht hg hs hp hu he (.inl rfl) hS N)
  intro t ht'
  apply h₁.piece (F:= (D.next t).root) hz
  by_cases hj : i = 0
  · have hzero : r = 0 := by simp [hj] at hi; exact hi.symm
    cases hzero
    have hd : (D.next t).Legal J := by cases D;exact hD.2 t
    exact h.along_ends ht hu he hJ hd N
  obtain ⟨S,hS⟩ := hk t ht' hj
  have hj' : prev i < i := by
    change i.val-1 < i.val
    have hz := Fin.pos_iff_ne_zero.mpr hj
    omega
  have hu' : Sampling L bg (prev i) T := h.along_sampling ht hg hu he ho hj'.le
  exact hu'.child ho hj' rfl he hc (h.along_frozen ht hg hs hp hu he (.inr rfl) hS N)

end Hilbert16.Flags.Layout.TargetFamily
