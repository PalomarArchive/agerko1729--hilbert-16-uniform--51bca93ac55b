module

public import Hilbert16.Interior.SectorCollect

@[expose] public section

/-! # Limits along either large complex argument -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.Row
open Gevrey
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {b s : ℝ}
    (H : Row J b s) {X : Type*} {l : Filter X}
    {e : X → Bool} {z x : X → ℂ} {y : X → Y} {u : X → ℝ} {v : Y}

theorem fixed_limit (n : ℕ) (hz : ∀ᶠ w in l,z w ∈ (half (e w) b).region) (hy : ∀ᶠ w in l,y w ∈ J)
    (hr : Tendsto (fun w => ‖z w‖) l atTop) (ht : Tendsto y l (𝓝 v)) (hv : v ∈ J) :
    Tendsto (fun w => H.fn (e w) n (z w,y w)) l (𝓝 (H.jet n 0 v)) := by
  let K := H.B*(1/16)^n * H.A
  have hk : ∀ᶠ w in l, ‖H.fn (e w) n (z w,y w) - H.jet n 0 (y w)‖ ≤ K/‖z w‖ := by
    filter_upwards [hz,hy,hr.eventually_ge_atTop n] with w hz hy hn
    have he : growth s n (z w) = 1 := by simp [growth,max_eq_left (div_le_one_of_le₀ hn (norm_nonneg _))]
    simpa [Gevrey.sum,major,K,he,mul_div_assoc] using H.error _ n 1 _ hz _ hy
  have hf := squeeze_zero_norm' hk (hr.const_div_atTop K)
  have ho := (H.analytic n 0 _ hv).continuousAt.tendsto.comp ht
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hf.add ho

theorem inner_limit (hs : s ≤ 1) (hz : ∀ᶠ w in l,z w ∈ (half (e w) b).region)
    (hy : ∀ᶠ w in l,y w ∈ J) (he : ∀ᶠ w in l, Envelope s (u w) (z w) (x w))
    (hu : Tendsto u l atTop) (hr : ∀ᶠ w in l,1 ≤ ‖z w‖) (hx : Tendsto x l (𝓝 0)) {c : ℂ}
    (hf : Tendsto (fun w => H.fn (e w) 0 (z w,y w)) l (𝓝 c)) :
    Tendsto (fun w => H.read (e w) (u w) (z w) (x w) (y w)) l (𝓝 c) := by
  let K := H.B*∑' n,prices 1 n
  have hk : ∀ᶠ w in l,‖H.read (e w) (u w) (z w) (x w) (y w) - H.fn (e w) 0 (z w,y w)‖ ≤ K*‖x w‖ := by
    filter_upwards [hz,hy,he,hu.eventually_ge_atTop 1,hr] with w hz hy he hu hr
    simpa only [Gevrey.sum,Finset.sum_range_one,piece,pow_zero,one_mul,pow_one] using H.suffix he hz hy 1 (by simpa) hs hr
  have hb := hx.norm.const_mul K
  rw [norm_zero,mul_zero] at hb
  simpa only [sub_add_cancel,zero_add] using (squeeze_zero_norm' hk hb).add hf

theorem collected_limit (ho : IsOpen J) (hz : ∀ᶠ w in l,z w ∈ (half (e w) b).region)
    (hy : ∀ᶠ w in l,y w ∈ J) (he : ∀ᶠ w in l, Envelope s (u w) (z w) (x w))
    (hu : Tendsto u l atTop) (hr : Tendsto (fun w => ‖z w‖) l atTop) {a : ℂ}
    (hx : Tendsto x l (𝓝 a)) (ha : ‖a‖ < 8) (ht : Tendsto y l (𝓝 v)) (hv : v ∈ J) :
    Tendsto (fun w => H.read (e w) (u w) (z w) (x w) (y w)) l (𝓝 (H.column 0 (a,v))) := by
  let m := fun w => ⌊u w⌋₊
  have hm : Tendsto m l atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    exact (hu.eventually_ge_atTop N).mono fun _ h => Nat.le_floor h
  have hb := hr.const_div_atTop H.A
  have hh : ∀ᶠ w in l,‖H.read (e w) (u w) (z w) (x w) (y w) - H.column 0 (x w,y w)‖ ≤
      2*H.B*(H.A/‖z w‖) + 8*H.B*decay (m w) := by
    filter_upwards [hz,hy,he,hu.eventually_ge_atTop 0,hb.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
      with w hz hy he hu hb
    simpa [Gevrey.sum,major,mul_assoc] using H.inverse_error (j:=1) he hz hy (Nat.floor_le hu) (by simpa using hb)
  have hc := (hb.const_mul (2*H.B)).add ((sums_decay.summable.tendsto_atTop_zero.comp hm).const_mul (8*H.B))
  simp only [mul_zero,add_zero] at hc
  have hd := (H.column_hol ho 0 _ ⟨mem_ball_zero_iff.mpr ha,hv⟩).continuousAt.tendsto.comp (hx.prodMk_nhds ht)
  simpa only [comp_apply,sub_add_cancel,zero_add] using (squeeze_zero_norm' hh hc).add hd

end Hilbert16.Transfer.Sector.Row
