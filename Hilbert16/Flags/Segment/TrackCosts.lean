module

public import Hilbert16.Flags.Segment.Restore
public import Hilbert16.Flags.BandComposition

@[expose] public section

/-! Cost comparison for a scalar or a norm, including the
cutoff defects of a restored independent sample. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

variable {δ : ℝ} {F G : β × ℂ → ℂ} {O : β → Set ℂ}

lemma Costs.of_le (h : T.Costs i k O F) (he : ∀ᶠ x in T.points k O,‖G x‖ ≤ ‖F x‖) :
    T.Costs i k O G := by
  obtain ⟨ε,he',r,hr,h⟩ := h
  refine ⟨ε,he',r,hr,?_⟩
  filter_upwards [he,h] with x he h
  rcases h with hz|⟨W,hw,hb⟩
  · rw [hz,norm_zero] at he
    exact .inl (norm_le_zero_iff.mp he)
  exact .inr ⟨W,hw,he.trans hb⟩

def magnitude {E : Type} [Norm E] (f : β × ℂ → E) (x : β × ℂ) := (‖f x‖:ℂ)

@[simp] lemma norm_magnitude {E : Type} [NormedAddCommGroup E] (f : β × ℂ → E) (x : β × ℂ) :
    ‖magnitude f x‖ = ‖f x‖ := by simp [magnitude]

lemma Costs.magnitude (h : T.Costs i k O F) : T.Costs i k O (magnitude F) :=
  h.of_le (.of_forall fun _ => (norm_magnitude ..).le)

omit [Fintype ι] in
theorem Restores.jetCost (h : T.Restores bg i g) {r : ℝ} (hr : 0 < r)
    (he : ∀ᶠ x in T.points 0 (T.active i δ),L.JetDamped i (g x) r ‖G x‖) :
    T.Costs i 0 (T.active i δ) G := by
  refine ⟨1,⟨one_pos,le_rfl⟩,r/8,by positivity,?_⟩
  filter_upwards [he,h.cover.filter_mono (T.active_zone _ _ _),T.here 0 (T.active i δ)] with x he hc hx
  let D := T.D x.1
  have hu := hc.jet le_rfl hr.le he
  generalize hv : ‖G x‖ = v at hu
  cases hu with
  | zero => exact .inl (norm_eq_zero.mp hv)
  | cutoff j s hd ho hl hs hb =>
    refine .inr ⟨_,?_,hv.le.trans hb⟩
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl (D.zone_sector _ hx.1.1) hd ho hl hs ((D.motion i).buffer _ hx.1.1)
      (fun h => (lt_irrefl _ h).elim)

end Hilbert16.Flags.Layout.Moving
