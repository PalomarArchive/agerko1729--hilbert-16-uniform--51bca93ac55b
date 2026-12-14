module

public import Hilbert16.Transfer.Comparable.Holo

@[expose] public section

/-! Exponential error and convergence to the zero charge. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster

lemma gap : ∃ H > (0:ℝ), P.R.cut H = {[0]} := by
  have hv : ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ k ∈ P.R.cut 1, Rates.key k ≠ 0 → H < Rates.key k := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    by_cases h : Rates.key k=0
    · exact .of_forall fun _ ht => (ht h).elim
    obtain ⟨hl,_,_⟩ := (P.R.mem_cut _ _).mp hk
    obtain ⟨a,ha,he⟩ := hl.key
    have hf := lt_of_le_of_ne ((P.R.nonneg (hl.mem _ ha)).trans_eq he) (Ne.symm h)
    exact ((eventually_lt_nhds hf).filter_mono nhdsWithin_le_nhds).mono fun _ hh _ => hh
  obtain ⟨H,h₀,h₁,hv⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (zero_lt_one: (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds).and hv)).exists
  refine ⟨H,h₀,Finset.ext fun k => ?_⟩
  rw [P.R.mem_cut,Finset.mem_singleton]
  constructor
  · rintro ⟨hk,hf,he⟩
    exact P.R.zero_only hk hf (by_contra fun hn => he.not_gt (hv _ ((P.R.mem_cut _ _).mpr ⟨hk,hf,he.trans h₁.le⟩) hn))
  rintro rfl
  exact ⟨P.R.legal_zero,by simp [Flat],h₀.le⟩

def truncate (H : ℝ) := F.truncate P.R H ∘ P.coords

variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

theorem estimate {H : ℝ} (hH : 0 ≤ H) :
    Expansion.Estimate (T.points 0 (T.zone r)) (T.re r)
      (T.eval ord P.value - T.eval ord (P.truncate H)) (H*P.ρ/8) := by
  let G := (P.R.guard H).some
  let C := G.constant*∑' w, F.B.weightOf w
  have ha := (P.slope_zero h).eventually (Metric.ball_mem_nhds _ G.pos)
  refine ⟨C,?_⟩
  filter_upwards [ha,(h.band.higher (Fin.zero_le r)).mem,P.region h hs,P.lower h hs] with x ha hy hz hl
  refine (P.admits.estimate G (mem_ball_zero_iff.mp ha) (h.subset hy) hz).trans ?_
  rw [sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C)
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl hH]))
    (Real.exp_pos _).le (Real.exp_pos _).le

theorem near {k : Filter (β × ℂ)} (hk : k ≤ T.points 0 (T.zone r)) {y : Y} (hy : y ∈ K)
    (ho : Tendsto ord k (𝓝 y)) : Tendsto (T.eval ord P.value) k (𝓝 (P.base y)) := by
  obtain ⟨H,hH,hv⟩ := P.gap
  have ht : P.truncate H = P.coefficient [0] := by
    funext x
    simp [truncate,Cluster.Family.truncate,hv,coords,coefficient,Cluster.value]
  have he := P.estimate h hs hH.le
  rw [ht] at he
  have hd : Expansion.Decays _ _ _ := ⟨_,by have := P.rate; positivity,he⟩
  have hf := (hd.tendsto (T.re_large r 0)).mono_left hk
  have ha := P.coeff_hol P.R.legal_zero (by simp [Flat]) (h.subset hy)
  have hc : Tendsto (T.eval ord (P.coefficient [0])) k (𝓝 (P.base y)) :=
    ha.continuousAt.tendsto.comp (((P.slope_zero h).mono_left hk).prodMk_nhds ho)
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hf.add hc

theorem extract {D : P.R.Keys → Tree n Y r.val}
    (hd : ∀ v x, x ∈ P.valid → P.row v x = (D v).root x)
    (d : ℝ) (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) : ∃ s : Finset P.R.Keys,
    (P.R.spectrum P.rate).cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar r ε)) (T.re r) (T.eval ord P.value -
        ∑ v ∈ s, Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) d := by
  have hp := P.rate
  let H := 8*|d|/P.ρ
  have h₀ : 0 ≤ H := by unfold H; positivity
  have ht : H*P.ρ=8*|d| := div_mul_cancel₀ _ hp.ne'
  let S := P.R.spectrum P.rate
  refine ⟨S.cut (H*P.ρ),fun v hv => (S.mem_cut _ _).mpr (((S.mem_cut _ _).mp hv).trans ?_),?_⟩
  · rw [ht]; linarith [le_abs_self d,abs_nonneg d]
  have hle : d ≤ H*P.ρ/8 := by rw [ht]; linarith [le_abs_self d]
  obtain ⟨C,hC⟩ := (P.estimate h hs h₀).weaken ((T.re_large r 0).eventually_ge_atTop 0) hle
  refine ⟨C,Eventually.filter_mono (T.collar_zone _ _ he) ?_⟩
  filter_upwards [hC,P.point_valid h,P.region h hs] with x h' hx hz
  have ha : T.eval ord (P.truncate H) x = (∑ v ∈ S.cut (H*P.ρ),
      Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) x := by
    change F.truncate _ _ (P.coords (T.point ord x)) = _
    rw [P.rows H _ (P.Q_ne hz),Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd _ _ hx]
    simp only [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    rfl
  simpa only [Pi.sub_apply,ha] using h'

end Comparable
end Hilbert16.Flags.Layout

