module

public import Hilbert16.Transfer.Gevrey.JetBounds
public import Hilbert16.Flags.Freezing.Tests

@[expose] public section

/-! A difference estimate for jets of analytic operations. The two
inner maps agree at the evaluation point, so only their higher
derivatives contribute to the difference. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
namespace jetSize
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n N k : ℕ} {x : Point n Y} {u v : Point n Y → ℂ} {A B D : ℝ}

lemma nonneg (N) (u : Point n Y → ℂ) (x : Point n Y) : 0 ≤ jetSize N u x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma single (u : Point n Y → ℂ) (x : Point n Y) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k u x‖ ≤ jetSize N u x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j u x‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

lemma bound (hb : ∀ k ≤ N,‖iteratedFDeriv ℝ k u x‖ ≤ B) : jetSize N u x ≤ (N+1)*B := by
  simpa [jetSize] using Finset.sum_le_sum (s := Finset.range (N+1))
    (fun k hk => hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

lemma add (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u+v) x ≤ jetSize N u x + jetSize N v x := by
  simp only [jetSize,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedFDeriv_add_apply (hu.of_le (by exact_mod_cast h)) (hv.of_le (by exact_mod_cast h))]
  exact norm_add_le _ _

lemma sub (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u-v) x ≤ jetSize N u x + jetSize N v x := by
  simp only [jetSize,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedFDeriv_sub_apply (hu.of_le (by exact_mod_cast h)) (hv.of_le (by exact_mod_cast h))]
  exact norm_sub_le _ _

lemma mul (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u*v) x ≤ ((N+1)*2^N)*jetSize N u x*jetSize N v x := by
  rw [mul_assoc ((N+1:ℝ)*_),mul_assoc]
  apply bound
  intro k hk
  have hh := Gevrey.jet_mul hu hv hk (fun j hj => single u x (hj.trans hk)) (fun j hj => single v x (hj.trans hk))
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
    (mul_nonneg (nonneg _ _ _) (nonneg _ _ _)))

lemma compose_error {g : F → ℂ} {a b : E → F} {x : E} (ha : ContDiffAt ℝ N a x)
    (hb : ContDiffAt ℝ N b x) (he : a x = b x) (hg : ContDiffAt ℝ N g (a x)) (hk : k ≤ N)
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (ha' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (hb' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j b x‖ ≤ A)
    (hg' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g (a x)‖ ≤ B)
    (hd : ∀ j ≤ N,‖iteratedFDeriv ℝ j (a-b) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (g ∘ a-g ∘ b) x‖ ≤ (Fintype.card (OrderedFinpartition k):ℝ)*(B*N*A^N*D) := by
  have hB := (norm_nonneg _).trans (hg' _ le_rfl)
  have hgb : ContDiffAt ℝ N g (b x) := he ▸ hg
  rw [iteratedFDeriv_sub_apply ((hg.comp x ha).of_le (by exact_mod_cast hk))
    ((hgb.comp x hb).of_le (by exact_mod_cast hk)),iteratedFDeriv_comp hg ha (by exact_mod_cast hk),
    iteratedFDeriv_comp hgb hb (by exact_mod_cast hk),← he]
  simp only [FormalMultilinearSeries.taylorComp,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  let h := iteratedFDeriv ℝ c.length g (a x)
  let u := fun i => iteratedFDeriv ℝ (c.partSize i) a x
  let v := fun i => iteratedFDeriv ℝ (c.partSize i) b x
  have hL := c.length_le.trans hk
  have hU : ‖u‖ ≤ A := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hA)).mpr
    fun i => ha' _ ((c.partSize_le i).trans hk)
  have hV : ‖v‖ ≤ A := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hA)).mpr
    fun i => hb' _ ((c.partSize_le i).trans hk)
  have hW : ‖u-v‖ ≤ D := by
    refine (pi_norm_le_iff_of_nonneg hD).mpr fun i => ?_
    have hi := (c.partSize_le i).trans hk
    have hh := hd _ hi
    rw [iteratedFDeriv_sub_apply (ha.of_le (by exact_mod_cast hi)) (hb.of_le (by exact_mod_cast hi))] at hh
    exact hh
  have hh := c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le h h u v
  simp only [sub_self,norm_zero,zero_mul,add_zero] at hh
  refine hh.trans ?_
  have hp := (pow_le_pow_left₀ (by positivity) (max_le hU hV) (c.length-1)).trans
    (pow_le_pow_right₀ hA ((Nat.sub_le _ _).trans hL))
  have hH := hg' _ hL
  exact mul_le_mul (mul_le_mul (mul_le_mul hH (by exact_mod_cast hL) (by positivity) hB)
    hp (by positivity) (by positivity)) hW (norm_nonneg _) (by positivity)

lemma vector {ι : Type} [Fintype ι] (u : ι → E → ℂ) {x : E}
    (hs : ∀ i,ContDiffAt ℝ N (u i) x) (hk : k ≤ N)
    (ha : 0 ≤ A) (hu : ∀ i,‖iteratedFDeriv ℝ k (u i) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ k (fun w i => u i w) x‖ ≤ A := by
  let f := fun w i => u i w
  have hf : ContDiffAt ℝ N f x := contDiffAt_pi.mpr hs
  refine ContinuousMultilinearMap.opNorm_le_bound ha fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let p : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hp := p.iteratedFDeriv_comp_left hf (i := k) (by exact_mod_cast hk)
  have hh := (iteratedFDeriv ℝ k (u i) x).le_opNorm v
  change ‖iteratedFDeriv ℝ k (p ∘ f) x v‖ ≤ _ at hh
  rw [hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hu i) (by positivity))

def factor (N : ℕ) := ∑ k ∈ Finset.range (N+1),
    ((k.factorial:ℝ)+(Fintype.card (OrderedFinpartition k):ℝ)*N)

lemma composition {g : F → ℂ} {a b : Point n Y → F} (ha : ContDiffAt ℝ N a x)
    (hb : ContDiffAt ℝ N b x) (he : a x = b x) (hg : ContDiffAt ℝ N g (a x))
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (ha' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (hb' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j b x‖ ≤ A)
    (hg' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g (a x)‖ ≤ B)
    (hd : ∀ j ≤ N,‖iteratedFDeriv ℝ j (a-b) x‖ ≤ D) :
    jetSize N (g ∘ a) x ≤ factor N * B * A^N ∧
    jetSize N (g ∘ a - g ∘ b) x ≤ factor N * B * A^N * D := by
  have hB := (norm_nonneg _).trans (hg' _ le_rfl)
  simp only [jetSize,factor,Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hh := Gevrey.jet_comp ha hg hk' (A := A) (fun j hj hj' =>
      (ha' _ (hj'.trans hk')).trans (by simpa using pow_le_pow_right₀ hA hj))
      (fun j hj => hg' _ (hj.trans hk'))
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
      (pow_le_pow_right₀ hA hk') (by positivity) (by positivity))
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine (compose_error ha hb he hg hk' hA hD ha' hb' hg' hd).trans ?_
  rw [add_mul,add_mul,add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact le_of_eq (by ring)

end jetSize
end Hilbert16.Flags.Layout
