module

public import Hilbert16.Flags.JetLoss
public import Hilbert16.Implicit.Graph

@[expose] public section

/-! Composition on a graph allows untranslated base
points, however large the horizontal coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}

theorem JetLoss.comp_with {g : α → E → F} (hg : JetLoss l V W N g (fun a => f a (x a)))
    (hf : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)) (hv : Tendsto V l atTop)
    {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ᶠ a in l,∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (A*V a)) :
    JetLoss l V W N (fun a => g a ∘ f a) x := by
  obtain ⟨B,hb⟩ := hg.size
  refine ⟨(hg.regular.and hf).mono (fun a h => h.1.comp _ h.2),1+B+N*A,?_⟩
  have h' := (Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (N.factorial:ℝ)
  filter_upwards [hg.regular,hf,hv.eventually_ge_atTop 0,he,hb,h',hg.nonneg] with a hg hf hv ha hb he hw k hk
  have h₁ : 1 ≤ Real.exp (A*V a) := Real.one_le_exp_iff.mpr (mul_nonneg hA hv)
  have h := Transfer.Gevrey.jet_comp (A:=Real.exp (A*V a)) hf hg hk
    (fun i h hi => (ha _ h (hi.trans hk)).trans (by simpa using pow_le_pow_right₀ h₁ h))
    (fun i hi => hb i (hi.trans hk))
  rw [add_mul,add_mul,one_mul,mul_assoc,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
  have h₂ : (k.factorial:ℝ) ≤ Real.exp (V a) := le_trans (by exact_mod_cast Nat.factorial_le hk) he
  refine h.trans ?_
  calc
    _ ≤ Real.exp (V a) * (Real.exp (B*V a)*W a) * Real.exp (A*V a)^N := by gcongr
    _ = _ := by ring

theorem JetLoss.comp {g : α → E → F} (hg : JetLoss l V W N g (fun a => f a (x a)))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : JetLoss l V W N (fun a => g a ∘ f a) x := by
  obtain ⟨A,hA,ha⟩ := hf.common hv
  exact hg.comp_with hf.regular hv hA (ha.mono fun _ h k _ hk => h k hk)

lemma ExpJets.centered_id (hv : Tendsto V l atTop) : ExpJets l V N (fun a t => t-x a) x := by
  refine ⟨.of_forall fun _ => contDiffAt_id.sub contDiffAt_const,fun k _ => ?_⟩
  apply (ExpBound.const hv (iteratedFDeriv ℝ k (id:X → X) 0)).of_le
  refine .of_forall fun a => ?_
  have h := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=(id:X → X)) k (-x a) (x a)
  simp only [id_eq,add_neg_cancel,← sub_eq_add_neg] at h
  rw [h]

theorem JetLoss.graph {g : α → X × E → F} (hg : JetLoss l V W N g (fun a => (x a,f a (x a))))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) :
    JetLoss l V W N (fun a => g a ∘ Implicit.graph (f a)) x := by
  obtain ⟨A,hA,ha⟩ := ((ExpJets.centered_id hv).prodMk hf hv).common hv
  have h₁ : ∀ᶠ a in l,ContDiffAt ℝ N (Implicit.graph (f a)) (x a) :=
    hf.regular.mono fun _ h => contDiffAt_id.prodMk h
  refine hg.comp_with (f:=fun a => Implicit.graph (f a)) h₁ hv hA ?_
  filter_upwards [h₁,ha] with a h ha k hk hN
  have he : (fun t => Implicit.graph (f a) t - (x a,0)) = fun t => (t-x a,f a t) := by ext t <;> simp [Implicit.graph]
  rw [← Transfer.Gevrey.jet_sub_const h hN (by omega) (x a,0),he]
  exact ha _ hN

theorem ExpJets.graph {g : α → X × E → F} (hg : ExpJets l V N g (fun a => (x a,f a (x a))))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : ExpJets l V N (fun a => g a ∘ Implicit.graph (f a)) x :=
  ((hg.loss hv).graph hf hv).unweighted

end Hilbert16.Flags

