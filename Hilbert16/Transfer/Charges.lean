module

public import Hilbert16.Transfer.Head

@[expose] public section

/-! Growth of a partial charge on a band. This also controls
powers of faster dependent scales whose children occur in the charge. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


variable (c : Fin (n+1) → ℝ) {S : Finset (Fin (n+1))} {r : Fin (n+1)} {M : ℝ}

lemma re_buffer (hA : 0 < A) (hj : j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.zone i), |T.re j x| ≤ (1+1/A)*T.re i x := by
  rcases hj.eq_or_lt with rfl | hj
  · filter_upwards [(T.re_large j k).eventually_ge_atTop 0] with x hx
    rw [abs_of_nonneg hx]
    exact le_mul_of_one_le_left hx (by linarith [one_div_pos.mpr hA])
  have hn : ∀ᶠ x in T.points k (T.zone i), ∀ u ∈ Finset.Iio i, 0 ≤ T.re u x :=
    (eventually_all_finset _).mpr fun u hu => (T.nonneg k u).filter_mono
      ((T.sectors k i).trans (T.nested_log (Finset.mem_Iio.mp hu).le k))
  filter_upwards [hn,T.buffer i k,(T.re_large i k).eventually_ge_atTop 0] with x hn ht hv
  have h := Finset.mem_Iio.mpr hj
  rw [abs_of_nonneg (hn _ h)]
  have ha : T.re j x ≤ T.re i x / A := (Finset.single_le_sum hn h).trans ((le_div_iff₀ hA).mpr (by rw [mul_comm]; exact ht))
  rw [add_mul,one_mul,one_div_mul_eq_div]
  linarith

lemma layer_linear (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i) (k) :
    ∃ D ≥ (0:ℝ), ∀ᶠ x in T.points k (T.zone i), |(T.layer c S x).re| ≤ D*T.re i x := by
  let D := ∑ j ∈ S, |c j|
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S, c j ≠ 0 → |T.re j x| ≤ (1+1/A)*T.re i x := by
    refine (eventually_all_finset S).mpr fun j hj => ?_
    by_cases ht : c j = 0
    · exact Eventually.of_forall fun _ h => (h ht).elim
    exact (T.re_buffer hA (hc j hj ht) k).mono fun _ h _ => h
  refine ⟨D*(1+1/A),by positivity,?_⟩
  filter_upwards [h] with x hx
  rw [T.layer_re,mul_assoc,show D = ∑ j ∈ S, |c j| from rfl,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  by_cases he : c j = 0
  · simp [he]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j hj he) (abs_nonneg _)

lemma charge_growth (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ M) (v : ℝ) :
    T.Growth i k (T.zone i) (Expansion.weight (T.layer c S+G) v) := by
  obtain ⟨D,hD,h⟩ := T.layer_linear c hA hc k
  refine ⟨|v| * D,by positivity,|v| * |M|,by positivity,?_⟩
  filter_upwards [hb,h] with x hb h
  have ht := (Complex.abs_re_le_norm _).trans (hb.trans (le_abs_self M))
  rw [Expansion.norm_weight,Real.exp_le_exp,Pi.add_apply,Complex.add_re]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h ht)) (abs_nonneg _)

lemma charge_regular (T : L.Moving m A B U p) (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i)
    (hh : ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ M) (v : ℝ) :
    T.Regular i k (T.zone i) (Expansion.weight (T.layer c S+G) v) := by
  refine Regular.of_hol ?_ (T.charge_growth c hA hc hb v)
  filter_upwards [hh,(T.layer_hol c S hc k).filter_mono (T.sectors k i)] with x hh hf
  exact (analyticAt_const.mul (hf.add hh)).cexp

lemma dependent_growth (hA : 0 < A) (hr : L.dep r) (hi : L.child r ≤ i)
    (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (k) :
    T.Growth i k (T.zone i) (T.Z r) := by
  let G := fun x : β × ℂ => T.b x.1 r x.2
  have ht : T.Z r = Expansion.weight (T.layer (L.coeff r) Finset.univ+G) 1 := by
    ext x
    simp only [Expansion.weight,Complex.ofReal_one,one_mul,Pi.add_apply]
    exact congrArg Complex.exp (T.log_rewrite hr x)
  rw [ht]
  exact T.charge_growth _ hA (fun _ _ h => (L.coeff_le_child h).trans hi) (T.background_bound hb hr k i) 1

end Hilbert16.Flags.Layout.Moving
