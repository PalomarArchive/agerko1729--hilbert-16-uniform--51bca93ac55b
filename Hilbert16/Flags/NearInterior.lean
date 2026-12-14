module

public import Hilbert16.Flags.DevelopAverage
public import Hilbert16.Flags.CoreSolve

@[expose] public section

/-! Recovery of a cleared coefficient, uniform on the real-centered
complex core, even when the ordinary data vary on a compact set. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {e : Exponent (n+1)} {d : ℕ}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k : ℕ} {y : Y}

theorem NearAll.core_zero [m.NeBot] (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D e 0 d) :
    Tendsto (T.eval ord (fun x => (powerFn e x)⁻¹ * D.root x)) (T.points (k+d) (T.core (Fin.last n) 1)) (𝓝 0) := by
  let V := T.delay k
  have hv := hi.delay k
  let R := V.bands ord J D
  have hr : V.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(V.match_bands D J ord).root]
    exact Moving.NearRow.whole (hf T hi).1
  have hh : ∀ σ, V.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have ht := ((hf T hi).leaf hl hv.subset hv.band hh he).normalized (hf.expands hl hv) hr
  rw [zero_add,(V.match_bands D J ord).root] at ht
  rw [← T.delay_points]
  refine ht.2.congr' (.of_forall fun x => ?_)
  rw [Pi.mul_apply,Moving.factors_inverse (ord := ord)]
  rfl

theorem NearTree.core_recovery (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord (residualValue D e)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt e
  obtain ⟨k,hk⟩ := hc.fits
  refine ⟨k+d,?_⟩
  filter_upwards [hk] with A hf β m _ B U p T ord K hi
  exact (hf.core_zero hc.legal hi hd).congr' (Eventually.of_forall fun x => (residual_eq D e _).symm)

lemma NearTree.interior_residual (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (residualValue D e) (L.interiorFilter bg y) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.core_recovery hv
  intro s hs
  refine ⟨J,hj,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord K hi
  exact (ha T hi).eventually hs

theorem NearTree.interior_limit (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (D.root / powerFn e) (L.interiorFilter bg y) (𝓝 (D.array e.toList y)) := by
  have ht := (h.legal.analytic_array e.toList _ (mem_of_mem_nhds hj)).continuousAt.tendsto.comp (L.interiorFilter_snd bg y)
  have hu := (h.interior_residual hv hj).add ht
  rw [zero_add] at hu
  exact hu.congr' (.of_forall fun _ => sub_add_cancel _ _)

end Hilbert16.Flags.Layout


