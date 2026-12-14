module

public import Hilbert16.Transfer.Relative.Contact

@[expose] public section

/-! Taylor coefficients under a multiplicative perturbation of
the slope. A pole already normalized by a power of the slope
then needs no further normalization. -/

noncomputable section

namespace Hilbert16.Transfer.Relative

open Set Filter Topology Gevrey Slow Cluster.Residue
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Grid} {F : ℂ × Y → ℂ} {H : ℕ → Y → ℂ}
  {c d : ℂ} {v : ℝ} {y : Y} {x : ℂ × Y} {C K : ℝ}

def tilt (F : ℂ × Y → ℂ) (x : ℂ × Y) (z : ℂ) := F (x.1*(1+z),x.2)
def diff (F : ℂ × Y → ℂ) (k : ℕ) (x : ℂ × Y) := Taylor.term (tilt F x) k
def basis (j : ℕ) (z : ℂ) := (1+z)^j
def weight (k j : ℕ) := Taylor.term (basis j) k
def action (H : ℕ → Y → ℂ) (k j : ℕ) (y : Y) := weight k j * H j y
def jets (H : ℕ → Y → ℂ) (j : ℕ) (x : ℂ × Y) := H j x.2*x.1^j
def terms (H : ℕ → Y → ℂ) (N : ℕ) (x : ℂ × Y) := ∑ j ∈ Finset.range N,jets H j x

lemma basis_hol (j z) : AnalyticAt ℂ (basis j) z := (analyticAt_const.add analyticAt_id).pow j

lemma weight_le (k j) : ‖weight k j‖ ≤ (2:ℝ)^j := by
  have ht : Taylor.Disc (basis j) 1 (2^j) := ⟨one_pos,fun z _ => basis_hol j z,by
    intro z hz
    rw [basis,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_add_le (1:ℂ) z,norm_one (α := ℂ)]) _⟩
  simpa [weight] using ht.coefficient k

lemma tilt_hol (z) (h : AnalyticAt ℂ F (x.1*(1+z),x.2)) : AnalyticAt ℂ (tilt F x) z :=
  h.comp_of_eq ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).prod analyticAt_const) rfl

lemma diff_hol (h : AnalyticAt ℂ F x) (k : ℕ) : AnalyticAt ℂ (diff F k) x := by
  refine Taylor.hol (F := fun w : (ℂ × Y) × ℂ => tilt F w.1 w.2) ?_ k
  exact h.comp_of_eq (((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_const.add analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_fst)) (by simp)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] lemma diff_zero : diff F 0 = F := by funext x; simp [diff,Taylor.term,tilt]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma tilt_terms (N : ℕ) : tilt (terms H N) x = (fun z => ∑ j ∈ Finset.range N,jets H j x*basis j z) := by
  funext z
  simp only [tilt,terms,jets,basis,mul_pow,mul_assoc]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma terms_hol (N z) : AnalyticAt ℂ (tilt (terms H N) x) z := by
  rw [tilt_terms]
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (basis_hol j z)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma diff_terms (N k) : diff (terms H N) k x = terms (action H k) N x := by
  have ha (j) : AnalyticAt ℂ (fun z => jets H j x*basis j z) 0 := analyticAt_const.mul (basis_hol _ _)
  unfold diff Taylor.term
  rw [tilt_terms,iteratedDeriv_fun_sum (fun j _ => (ha j).contDiffAt),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field]
  unfold jets action weight Taylor.term
  ring

end Hilbert16.Transfer.Relative
