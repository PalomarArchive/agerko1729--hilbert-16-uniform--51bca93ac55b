module

public import Hilbert16.Realization.Ordering

@[expose] public section

/-! Keeping the same fixed test while decreasing the inverse-rate
margin and shifting the left end of the ray. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Defects Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}

lemma side_lower_of (hz : z ∈ D.sector i) (e : ℝ)
    (ht : ∀ j ∈ Finset.Iio i, L.reScale a b j z ≤
      1 / (4 * A * ((Finset.Iio i).card + 1)) * L.reScale a b i z)
    (hc : ‖correction e (L.path a b i z)‖ ≤ 1/4 * L.reScale a b i z) :
    L.reScale a b i z / 2 ≤ (L.sideFn a b i A e z).re := by
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := D.fixed.pos.trans_le D.leading
  have hh := (Complex.abs_re_le_norm _).trans hc
  have hsum : ∑ j ∈ s, L.reScale a b j z ≤ s.card * (δ * L.reScale a b i z) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum ht)
  have h₁ : A * s.card * δ ≤ 1/4 := by unfold δ; field_simp; linarith
  have h₂ : A * (∑ j ∈ s, L.reScale a b j z) ≤ 1/4 * L.reScale a b i z := by
    linarith only [mul_le_mul_of_nonneg_left hsum ha.le,mul_le_mul_of_nonneg_right h₁ (D.nonneg hz)]
  have heq : (L.sideFn a b i A e z).re = L.reScale a b i z -
      A * (∑ j ∈ s, L.reScale a b j z) - (correction e (L.path a b i z)).re := by
    simp [sideFn,reScale,s]
  rw [heq]
  linarith only [h₂,le_of_abs_le hh]

lemma side_lower (i : Fin (n+1)) (he : 0 < ε) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → ∀ e ≥ (2:ℝ),
      L.reScale a b i z / 2 ≤ (L.sideFn a b i A e z).re := by
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := D.fixed.pos.trans_le D.leading
  have hd : 0 < δ := by unfold δ; positivity
  have ht : ∀ᶠ z in far (D.sector i), ∀ j ∈ s, ε ≤ D.margin i z →
      L.reScale a b j z ≤ δ * L.reScale a b i z :=
    (eventually_all_finset s).mpr fun j hj => D.order_cost (Finset.mem_Iio.mp hj) he hd
  have hc := D.correction_cost i he (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ht,hc,(eventually_mem_principal (D.sector i)).filter_mono inf_le_right]
    with z ht hc hz hm e hE
  exact D.side_lower_of hz e (fun j hj => ht j hj hm) (hc hm e hE)

lemma request (he : 0 < ε) (J : ℝ) : ∃ K, Request D.M 2 U ε J K D.N := by
  have ht := D.exponent.1.trans D.exponent.2
  obtain ⟨K,_,h⟩ := exists_request D.M 2 U ε J ht he
  refine ⟨K,{h with polynomial := D.order, order := ?_}⟩
  exact_mod_cast (show (2:ℝ) ≤ D.N by linarith [D.order])

/-- Any smaller positive margin is admissible after a finite shift. -/
theorem adjusted (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ B' ≤ B, L.Along a b D.M A B' 2 U ε D.N i 0 := by
  have ht : ∀ᶠ u : ℝ in atTop, ∀ j, ∀ z ∈ D.sector j, u ≤ z.re → ε ≤ D.margin j z →
      ∀ e ≥ (2:ℝ), L.reScale a b j z / 2 ≤ (L.sideFn a b j A e z).re := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨d,hd⟩ := eventually_far.mp (D.side_lower j he.1)
    exact (eventually_ge_atTop d).mono fun _ hu z hz hr => hd z hz (hu.trans hr)
  obtain ⟨u,hu,h₀⟩ := ((eventually_ge_atTop (-B)).and ht).exists
  let H := D.along i hi
  have h (v) (hv : - -u ≤ v) : -B ≤ v := by linarith
  refine ⟨-u,by linarith,?_,fun v hv => H.floor _ (h _ hv),fun v hv => H.large _ (h _ hv),
    fun r hr v hv => H.dep r hr _ (h _ hv),?_⟩
  · exact ⟨convex_Ici _,hi,H.track.fixed,fun j v hv => D.rates j v (h _ hv),
      fun j k hk v hv => D.gaps j k hk v (h _ hv),fun v hv => H.track.adjacent _ (h _ hv)⟩
  intro j z hz
  have hz' : z ∈ D.sector j := ⟨h _ hz.1,hz.2⟩
  let K := D.strip _ _ hz'
  refine { K with nest := ?_, lower := ?_ }
  · intro k hk
    exact (max_le_max_left _ he.2).trans (K.nest k hk)
  exact fun e hE hη => h₀ j z hz' (by linarith [hz.1]) hη e hE.1

end Hilbert16.Flags.Layout.TestPath
