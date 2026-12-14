module

public import Hilbert16.Flags.ExponentialJets

@[expose] public section

/-! Combining coordinates with exponentially bounded jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.ExpJets
variable {α I E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {l : Filter α} {V : α → ℝ} {x : α → E} {f g : α → E → F} {N : ℕ}

theorem add (hf : ExpJets l V N f x) (hg : ExpJets l V N g x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => f a t + g a t) x := by
  refine ⟨(hf.regular.and hg.regular).mono (fun _ h => h.1.add h.2),fun k hk => ?_⟩
  apply ((hf.size k hk).add (hg.size k hk) hv).of_le
  filter_upwards [hf.regular,hg.regular] with a hf hg
  change ‖iteratedFDeriv ℝ k (f a + g a) (x a)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk))]

theorem fin_sum {f : I → α → E → F} (s : Finset I)
    (hf : ∀ i ∈ s,ExpJets l V N (f i) x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => ∑ i ∈ s,f i a t) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (x:=x) (N:=N) (fun _ => (0:F)) (ExpBound.const hv 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hv

theorem smul {f : α → E → ℂ} (hf : ExpJets l V N f x) (c : ℂ) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => c*f a t) x := by
  refine ⟨hf.regular.mono (fun _ h => h.const_smul c),fun k hk => ?_⟩
  apply (ExpBound.const hv c).prod (hf.size k hk)
  filter_upwards [hf.regular] with a ha
  change ‖iteratedFDeriv ℝ k (c • f a) (x a)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (ha.of_le (by exact_mod_cast hk)),norm_smul]

theorem prodMk {g : α → E → G} (hf : ExpJets l V N f x) (hg : ExpJets l V N g x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => (f a t,g a t)) x := by
  refine ⟨(hf.regular.and hg.regular).mono (fun _ h => h.1.prodMk h.2),fun k hk => ?_⟩
  obtain ⟨A,ha⟩ := hf.size k hk
  obtain ⟨B,hb⟩ := hg.size k hk
  refine ⟨max A B,?_⟩
  filter_upwards [hf.regular,hg.regular,ha,hb,hv.eventually_ge_atTop 0] with a hf hg ha hb hv
  rw [iteratedFDeriv_prodMk hf hg (by exact_mod_cast hk)]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  exact max_le ((iteratedFDeriv ℝ k (f a) (x a)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A B) hv))) (by positivity)))
    ((iteratedFDeriv ℝ k (g a) (x a)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A B) hv))) (by positivity)))

theorem pi [Fintype I] {f : I → α → E → F} (hf : ∀ i,ExpJets l V N (f i) x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t i => f i a t) x := by
  have he : ∀ᶠ a in l,ContDiffAt ℝ N (fun t i => f i a t) (x a) :=
    (eventually_all.mpr fun i => (hf i).regular).mono fun _ h => contDiffAt_pi.mpr h
  refine ⟨he,fun k hk => ?_⟩
  obtain ⟨C,_,hc⟩ := ExpBound.common hv (fun i => (hf i).size k hk)
  refine ⟨C,?_⟩
  filter_upwards [he,hc] with a he hc
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let p : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have he' := p.iteratedFDeriv_comp_left he (i:=k) (by exact_mod_cast hk)
  have he'' : iteratedFDeriv ℝ k (fun t i => f i a t) (x a) v i = iteratedFDeriv ℝ k (f i a) (x a) v :=
    DFunLike.congr_fun he'.symm v
  rw [he'']
  exact ((iteratedFDeriv ℝ k (f i a) (x a)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hc i) (by positivity))

end Hilbert16.Flags.ExpJets

