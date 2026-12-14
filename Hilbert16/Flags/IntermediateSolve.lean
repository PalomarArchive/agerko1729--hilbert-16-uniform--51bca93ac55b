module

public import Hilbert16.Flags.TrialCharts
public import Hilbert16.Flags.SmoothTrials

@[expose] public section

/-! The uncharged child pivot admits a unique
smooth transverse solve on its active annulus. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp

variable {w : ι → ℝ} {U V : Tree n (ι → ℂ) (n+1)} {c : ℂ}
  (hu : L.RowPivot y bg w U V c A) (hf : L.RowFreezes bg y A i (U.centerRow i) S)
  (hd : p ≤ (d:ℝ)) (hi : i < Fin.last n)
local notation "H" => (fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))
local notation "r" => P.discSize (d+3)
variable (hfar : Tendsto P.anchor m l)
include hu hf hd hi hfar

theorem TargetJets.row_secant : ∀ᶠ δ in 𝓝[>] (0:ℝ),discs.Secant (P.part A p i δ) r H c := by
  let R := fun x => 3*r x
  have hr : ∀ᶠ x in m,R x ≤ 3*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h];exact le_rfl
  have hz : Tendsto r m (𝓝 0) := by
    have hz := ((ht.height.congr' (h.place.mono fun _ h => congrArg im h)).abs).pow (d+3)
    rw [abs_zero,zero_pow (by omega : d+3 ≠ 0)] at hz;exact hz
  have he : Tendsto Prod.snd (discs m R) (𝓝 0) := by
    refine squeeze_zero_norm' discs.width ?_
    simpa only [mul_zero,comp_def,R] using (hz.const_mul 3).comp (show Tendsto Prod.fst (discs m R) m from discs.base)
  have hx := (h.sweep (lift w) hr).trial_chart (ht.sweep _ hr) hg hs hM hA (hp.trans (lt_add_one p).le)
      hf (lift w) (z:=P.point ∘ Prod.fst) (t:=Prod.snd) (h.sweep_point (lift w) hr) he
  obtain ⟨ε,hε,k,hk,hrg,htd⟩ := ((TestPath.small_parameters one_pos).and hx).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1),h.linearizes ht hg hs hu hp hd i hr hfar] with δ hδ hv
  have hl : δ < ε := hδ.2.trans_lt (half_lt_self hε.1)
  have he := h.part_discs (i:=i) ht hg hs (lift w) hr hu.outer.pos hp (lt_add_one p) hd hδ.1.le hl
  refine ⟨?_,(hrg.mono fun _ h => h.1).filter_mono he,htd.mono_left he,?_⟩
  · filter_upwards [h.active_height ht hg hs hM hA hp ⟨hδ.1,hl.le.trans hε.2⟩ hi,
      (hz.eventually_le_const one_pos).filter_mono part_le] with x hh hx
    exact ⟨pow_pos (abs_pos.mpr hh) _,hx⟩
  refine hv.congr' ?_ .rfl
  filter_upwards [discs.base.eventually (h.reach.filter_mono part_le)] with x hx
  simp only [trialField,trialSweep,hx.point,L.joint_trial,zero_smul,add_zero]

theorem TargetJets.solve_row {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (fun x => nearestZero (H x)) =o[P.part A p i δ] r ∧
      ∀ᶠ x in P.part A p i δ, ‖nearestZero (H x)‖ < r x ∧ H x (nearestZero (H x)) = 0 ∧
        ∀ t,‖t‖ ≤ r x → H x t = 0 → t = nearestZero (H x) := by
  filter_upwards [h.row_secant ht hg hs hM hA hp hu hf hd hi hfar,
    TestedSpans.residual hu.row hu.value.analytic_center hj ht₀ hp i hu.base] with δ hr he
  refine hr.solve hu.outer.profile.unit ((he (d+3)).congr' ?_ .rfl)
  filter_upwards [h.reach.filter_mono part_le,hm.filter_mono part_le] with x hx hm
  simp only [trialField,hx.point,L.joint_trial,zero_smul,add_zero]
  refine sub_eq_self.mpr ?_
  unfold DiscEstimate.poly
  exact Finset.sum_eq_zero fun k hk => by rw [hm k (Finset.mem_range.mp hk),zero_div,mul_zero]

end Hilbert16.Flags.Layout.TargetFamily
