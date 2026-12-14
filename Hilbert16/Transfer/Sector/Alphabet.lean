module

public import Hilbert16.Transfer.Clusters.Profiles

@[expose] public section

/-! Scaled Taylor words for analytic equations with distinguished
forcing variables. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Alphabet
open Set Filter Topology Metric Cluster.Letters
open Flags.Generated (WordExpansion)
variable {P I : Type} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℂ P]

abbrev Carrier (P I : Type) := P × (I → ℂ) × ℂ
abbrev Letter (I : Type) := Option I
def lives (H : Set I) : Set (Letter I) := some '' H
abbrev Word (H : Set I) := Active (lives H)
def cells (a : I → ℂ) (z : ℂ) (i : Option I) := i.elim z a
abbrev Field (P I : Type) := P × (Letter I → ℂ) → ℂ
def lift (f : Carrier P I → ℂ) : Field P I := fun x => f (x.1,x.2 ∘ some,x.2 none)
def origin (p : P) : Carrier P I := (p,0,0)
def state (i : Option I) := i.elim (1:ℕ) (fun _ => 0)

lemma expansion {p : P} {f : Carrier P I → ℂ} (h : AnalyticAt ℂ f (p,0,0)) :
    Nonempty (WordExpansion p (lift f)) := by
  classical
  apply Flags.Generated.exists_wordExpansion
  have hv (i : Option I) : AnalyticAt ℂ (fun x : P × (Letter I → ℂ) => x.2 i) (p,0) :=
    ((ContinuousLinearMap.proj i : (Letter I → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
  exact h.comp_of_eq (analyticAt_fst.prod ((AnalyticAt.pi (fun i => hv (some i))).prod (hv none))) rfl

variable {H : Set I} {p : P} {f : Field P I} (T : WordExpansion p f) {r A d t : ℝ}

lemma sum (y : P) (hy : y ∈ ball p T.radius) (g : Option I → ℂ) (hg : ‖g‖ ≤ T.span) :
    HasSum (fun w : Word H => T.coeff w.val y * (w.val.map g).prod)
      (f (y,g)-f (y,erase (lives H) g)) := by
  refine active_sum (lives H) (v:=fun w => T.coeff w y) (T.sums _ hy g hg) (T.sums _ hy (erase (lives H) g) ?_)
  rw [pi_norm_le_iff_of_nonneg T.span_pos.le]
  intro i
  unfold erase
  split_ifs
  · simpa using T.span_pos.le
  exact (norm_le_pi_norm g i).trans hg

lemma cells_le {a : I → ℂ} {z : ℂ} (ha : ‖a‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖cells a z‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)]
  rintro (_|i)
  · exact hz
  exact (norm_le_pi_norm a i).trans ha

omit [Fintype I] in
lemma factors {g : Option I → ℂ} (h : ∀ i, ‖g i‖*Real.exp A ≤ r) (w : List (Option I)) :
    ‖(w.map g).prod‖*Real.exp (A*w.length) ≤ r^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hr := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (h i)
    simp only [List.map_cons,List.prod_cons,List.length_cons,norm_mul,Nat.cast_succ,mul_add,
      mul_one,Real.exp_add,pow_succ]
    convert mul_le_mul ih (h i) (by positivity) (by positivity) using 1; ring

omit [Fintype I] in
lemma active {g : Option I → ℂ} (h : ∀ i, ‖g i‖*Real.exp A ≤ r)
    (ha : ∀ i, ‖g (some i)‖*Real.exp A ≤ d*r) (w : Word H) :
    ‖(w.val.map g).prod‖*Real.exp (A*w.val.length) ≤ d*r^w.val.length := by
  classical
  obtain ⟨_,hi,j,_,rfl⟩ := w.2
  have hv := List.perm_cons_erase hi
  rw [(hv.map g).prod_eq,hv.length_eq,List.map_cons,List.prod_cons,List.length_cons,norm_mul,
    Nat.cast_succ,mul_add,mul_one,Real.exp_add,pow_succ]
  have hr := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (h none)
  convert mul_le_mul (factors h (w.val.erase (some j))) (ha j) (by positivity) (by positivity) using 1 <;> ring

def terms (r : ℝ) (y : Carrier P I) (w : Word H) :=
  (T.coeff w.val y.1 * (w.val.map (cells y.2.1 r)).prod) / (r:ℂ)

lemma hol {y : Carrier P I} (hy : y.1 ∈ ball p T.radius) (w : Word H) :
    AnalyticAt ℂ (fun v => terms T r v w) y := by
  have hu (i) : AnalyticAt ℂ (fun v : Carrier P I => cells v.2.1 r i) y := by
    cases i with
    | none => exact analyticAt_const
    | some i => exact ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have ht (l : List (Option I)) : AnalyticAt ℂ (fun v : Carrier P I => (l.map (cells v.2.1 r)).prod) y := by
    induction l with
    | nil => exact analyticAt_const
    | cons i l ih => exact (hu i).mul ih
  exact (((T.analytic _ _ hy).comp_of_eq analyticAt_fst rfl).mul (ht _)).div_const

end Hilbert16.Transfer.Sector.Alphabet
