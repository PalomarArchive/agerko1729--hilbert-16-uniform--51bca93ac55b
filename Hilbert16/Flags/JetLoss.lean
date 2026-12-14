module

public import Hilbert16.Flags.ExponentialChain

@[expose] public section

/-! A common factor in finite jet bounds survives
linear operations and composition. It may vanish. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}

structure JetLoss (l : Filter α) (V W : α → ℝ) (N : ℕ) (f : α → X → E) (x : α → X) : Prop where
  regular : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)
  size : ∃ C,∀ᶠ a in l,∀ k ≤ N,‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (C*V a)*W a

lemma ExpJets.loss (h : ExpJets l V N f x) (hv : Tendsto V l atTop) : JetLoss l V 1 N f x := by
  obtain ⟨C,_,hc⟩ := h.common hv
  exact ⟨h.regular,C,by simpa only [Pi.one_apply,mul_one] using hc⟩

lemma JetLoss.unweighted (h : JetLoss l V 1 N f x) : ExpJets l V N f x := by
  obtain ⟨C,hc⟩ := h.size
  exact ⟨h.regular,fun k hk => ⟨C,hc.mono fun _ h => by simpa using h k hk⟩⟩

lemma JetLoss.nonneg (h : JetLoss l V W N f x) : ∀ᶠ a in l,0 ≤ W a := by
  obtain ⟨C,hc⟩ := h.size
  exact hc.mono fun _ h => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h N le_rfl)) (Real.exp_pos _)

lemma JetLoss.congr (h : JetLoss l V W N f x) (he : ∀ᶠ a in l,f a =ᶠ[𝓝 (x a)] g a) : JetLoss l V W N g x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨(h.regular.and he).mono (fun _ h => h.1.congr_of_eventuallyEq h.2.symm),C,?_⟩
  filter_upwards [he,hc] with a he hc k hk
  rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hc k hk

lemma JetLoss.lower {k : ℕ} (h : JetLoss l V W N f x) (hk : k ≤ N) : JetLoss l V W k f x := by
  obtain ⟨C,hc⟩ := h.size
  exact ⟨h.regular.mono (fun _ h => h.of_le (by exact_mod_cast hk)),C,hc.mono fun _ h j hj => h j (hj.trans hk)⟩

lemma ExpJets.lower {k : ℕ} (h : ExpJets l V N f x) (hk : k ≤ N) : ExpJets l V k f x :=
  ⟨h.regular.mono (fun _ h => h.of_le (by exact_mod_cast hk)),fun j hj => h.size j (hj.trans hk)⟩

lemma JetLoss.diff (h : JetLoss l V W (N+1) f x) : JetLoss l V W N (fun a => fderiv ℝ (f a)) x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨h.regular.mono (fun _ h => h.fderiv_right (by simp)),C,?_⟩
  filter_upwards [hc] with a hc j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact hc _ (by omega)

lemma ExpJets.next (hv : ExpBound l V (fun a => f a (x a)))
    (hd : ExpJets l V N (fun a => fderiv ℝ (f a)) x)
    (ha : ∀ᶠ a in l,ContDiffAt ℝ (N+1:ℕ) (f a) (x a)) : ExpJets l V (N+1) f x := by
  refine ⟨ha,fun k hk => ?_⟩
  cases k with
  | zero => exact hv.of_le (.of_forall fun _ => (norm_iteratedFDeriv_zero ..).le)
  | succ k => exact (hd.size k (by omega)).of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_fderiv])

lemma JetLoss.add (h : JetLoss l V W N f x) (h' : JetLoss l V W N g x) (hv : Tendsto V l atTop) :
    JetLoss l V W N (fun a => f a+g a) x := by
  obtain ⟨B,hb⟩ := h.size
  obtain ⟨C,hc⟩ := h'.size
  have he (c : ℝ) : ExpBound l V (fun a => Real.exp (c*V a)) :=
    ⟨c,.of_forall fun _ => (Real.norm_of_nonneg (Real.exp_pos _).le).le⟩
  obtain ⟨D,hd⟩ := (he B).add (he C) hv
  refine ⟨(h.regular.and h'.regular).mono (fun _ h => h.1.add h.2),D,?_⟩
  filter_upwards [h.regular,h'.regular,hb,hc,hd,h.nonneg] with a hf hg hb hc hd hw j hj
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))]
  refine (norm_add_le _ _).trans ((add_le_add (hb j hj) (hc j hj)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) hw

lemma JetLoss.linear (h : JetLoss l V W N f x) (hv : Tendsto V l atTop) (L : E →L[ℝ] F) :
    JetLoss l V W N (fun a => L ∘ f a) x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨h.regular.mono (fun _ h => L.contDiff.contDiffAt.comp _ h),1+C,?_⟩
  filter_upwards [h.regular,hc,(Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop ‖L‖] with a hf hc hl k hk
  rw [add_mul,one_mul,Real.exp_add,mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast hk)).trans
    (mul_le_mul hl (hc k hk) (norm_nonneg _) (Real.exp_pos _).le)

end Hilbert16.Flags

