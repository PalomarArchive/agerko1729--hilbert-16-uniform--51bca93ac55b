module

public import Hilbert16.Transfer.Gevrey.JetBounds
public import Hilbert16.Implicit.Loss

@[expose] public section

/-! Bounds on real jets at an exponential scale.
Maps and evaluation points may both depend on the sample. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α I E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {l : Filter α} {V : α → ℝ}

def ExpBound (l : Filter α) (V : α → ℝ) (h : α → E) :=
  ∃ C,∀ᶠ x in l,‖h x‖ ≤ Real.exp (C*V x)

namespace ExpBound
variable {g : α → E} {h : α → F}

theorem of_le (hg : ExpBound l V g) (he : ∀ᶠ x in l,‖h x‖ ≤ ‖g x‖) : ExpBound l V h := by
  obtain ⟨C,hg⟩ := hg
  exact ⟨C,(he.and hg).mono fun _ h => h.1.trans h.2⟩

theorem bounded (hv : Tendsto V l atTop) {B : ℝ} (h : ∀ᶠ x in l,‖g x‖ ≤ B) : ExpBound l V g := by
  exact ⟨1,(h.and ((Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop B)).mono
    fun x h => by rw [one_mul]; exact h.1.trans h.2⟩

theorem const (hv : Tendsto V l atTop) (a : E) : ExpBound l V (fun _ => a) :=
  bounded hv (B:=‖a‖) (.of_forall fun _ => le_rfl)

theorem prod (hg : ExpBound l V g) (hh : ExpBound l V h) {f : α → G}
    (he : ∀ᶠ x in l,‖f x‖ ≤ ‖g x‖*‖h x‖) : ExpBound l V f := by
  obtain ⟨a,hg⟩ := hg
  obtain ⟨b,hh⟩ := hh
  refine ⟨a+b,?_⟩
  filter_upwards [hg,hh,he] with x hg hh he
  rw [add_mul,Real.exp_add];exact he.trans (mul_le_mul hg hh (norm_nonneg _) (Real.exp_pos _).le)

theorem common [Finite I] {f : I → α → E} (hv : Tendsto V l atTop) (hf : ∀ i,ExpBound l V (f i)) :
    ∃ C ≥ (0:ℝ),∀ᶠ x in l,∀ i,‖f i x‖ ≤ Real.exp (C*V x) := by
  choose c hc using hf
  obtain ⟨a,ha⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 0 a,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr hc,hv.eventually_ge_atTop 0] with x hx hv i
  exact (hx i).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((ha (mem_range_self i)).trans (le_max_right _ _)) hv))

theorem add {h : α → E} (hg : ExpBound l V g) (hh : ExpBound l V h) (hv : Tendsto V l atTop) :
    ExpBound l V (fun x => g x+h x) := by
  obtain ⟨a,hg⟩ := hg
  obtain ⟨b,hh⟩ := hh
  refine ⟨max a b + 1,?_⟩
  filter_upwards [hg,hh,hv.eventually_ge_atTop 1] with x hg hh hx
  have hx' : 0 ≤ V x := zero_le_one.trans hx
  have hu : 2 ≤ Real.exp (V x) := by linarith [Real.add_one_le_exp (V x)]
  rw [add_mul,one_mul,Real.exp_add]
  refine (norm_add_le _ _).trans ((add_le_add hg hh).trans ?_)
  calc
    _ ≤ Real.exp (max a b*V x)+Real.exp (max a b*V x) := by gcongr <;> simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (max a b*V x)).le]

end ExpBound

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {x : α → E} {f : α → E → F} {N : ℕ}

structure ExpJets (l : Filter α) (V : α → ℝ) (N : ℕ) (f : α → E → F) (x : α → E) : Prop where
  regular : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)
  size : ∀ k ≤ N,ExpBound l V (fun a => iteratedFDeriv ℝ k (f a) (x a))

namespace ExpJets

theorem common (h : ExpJets l V N f x) (hv : Tendsto V l atTop) :
    ∃ C ≥ (0:ℝ),∀ᶠ a in l,∀ k ≤ N,‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (C*V a) := by
  obtain ⟨C,hC,h⟩ := ExpBound.common (f:=fun (i : Fin (N+1)) a => ‖iteratedFDeriv ℝ i.val (f a) (x a)‖)
    hv (fun i => (h.size i.val (by omega)).of_le (.of_forall fun _ => by simp))
  exact ⟨C,hC,h.mono fun a h k hk => by simpa using h ⟨k,by omega⟩⟩

theorem const (c : α → F) (hc : ExpBound l V c) : ExpJets l V N (fun a _ => c a) x := by
  refine ⟨.of_forall fun _ => contDiffAt_const,fun k _ => hc.of_le (.of_forall fun _ => ?_)⟩
  by_cases h : k = 0
  · subst k;rw [norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero];exact norm_nonneg _

theorem at_limit {y : E} {f : E → F} (hv : Tendsto V l atTop) (hx : Tendsto x l (𝓝 y))
    (hf : ContDiffAt ℝ N f y) : ExpJets l V N (fun _ => f) x := by
  refine ⟨hx.eventually (hf.eventually (by simp)),fun k hk => ?_⟩
  have hh := ((hf.continuousAt_iteratedFDeriv (k:=k) (by exact_mod_cast hk)).norm.tendsto.comp hx)
  exact ExpBound.bounded hv (hh.eventually_le_const (lt_add_one _))

theorem comp {g : α → F → G} (hg : ExpJets l V N g (fun a => f a (x a)))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : ExpJets l V N (fun a => g a ∘ f a) x := by
  refine ⟨(hg.regular.and hf.regular).mono (fun a h => h.1.comp _ h.2),fun k hk => ?_⟩
  obtain ⟨B,_,hb⟩ := hg.common hv
  obtain ⟨A,hA,ha⟩ := hf.common hv
  refine ⟨1+B+k*A,?_⟩
  have he := (Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (k.factorial:ℝ)
  filter_upwards [hg.regular,hf.regular,hv.eventually_ge_atTop 0,ha,hb,he] with a hg hf hv ha hb he
  have h₁ : 1 ≤ Real.exp (A*V a) := Real.one_le_exp_iff.mpr (mul_nonneg hA hv)
  have h := Transfer.Gevrey.jet_comp (A:= Real.exp (A*V a)) hf hg hk
    (fun i h hi => (ha _ (hi.trans hk)).trans (by simpa using pow_le_pow_right₀ h₁ h))
    (fun i hi => hb i (hi.trans hk))
  rw [add_mul,add_mul,one_mul,mul_assoc,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (by positivity))

end ExpJets
end Hilbert16.Flags


