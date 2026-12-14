module

public import Hilbert16.Transfer.Annulus.Assigned
public import Hilbert16.Transfer.Annulus.Source
public import Hilbert16.Transfer.Root.Weight

@[expose] public section

/-! A single alphabet for the slow and fast analytic variables
of the annular transfer. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}

abbrev Ordinary (P : Type) (m n : ℕ) := Transfer.Sector.Alphabet.Carrier P (Ix m n)
def flatten (f : Phase (P × Amps m) (Amps n) → ℂ) (x : Ordinary P m n) :=
  f ((x.1,x.2.1 ∘ Sum.inl),x.2.1 ∘ Sum.inr,x.2.2)

lemma flatten_hol (hf : AnalyticAt ℂ f ((p,0),0,0)) : AnalyticAt ℂ (flatten f) (p,0,0) := by
  let v : Ordinary P m n := (p,0,0)
  have h (i : Ix m n) : AnalyticAt ℂ (fun x : Ordinary P m n => x.2.1 i) v :=
    ((ContinuousLinearMap.proj i : (Ix m n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  exact hf.comp_of_eq ((analyticAt_fst.prod (AnalyticAt.pi (fun j => h (.inl j)))).prod
    ((AnalyticAt.pi (fun j => h (.inr j))).prod (analyticAt_snd.comp analyticAt_snd))) rfl

abbrev Source (U : Assigned S E β) (p : P) (f : Phase (P × Amps m) (Amps n) → ℂ) :=
  Transfer.Sector.Annulus.Source U.mesh p (flatten f)
lemma exists_source (U : Assigned S E β) (hf : AnalyticAt ℂ f ((p,0),0,0)) : Nonempty (Source U p f) :=
  Transfer.Sector.Annulus.exists_source U.mesh (flatten_hol hf)

def input (x : Input (P × Amps m) n) : Ordinary P m n := (x.1.1,Sum.elim x.1.2 x.2.1,δ x.2.2)
abbrev locus (F : Source U p f) (e : Bool) (x : Input (P × Amps m) n) := F.site e (input x) (q x.2.2) (Q x.2.2)

lemma split_le {a : Amps m} {b : Amps n} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖Sum.elim a b‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)]
  rintro (i|i)
  · exact (norm_le_pi_norm _ i).trans ha
  exact (norm_le_pi_norm _ i).trans hb

lemma erase_eq (a : Amps m) (b : Amps n) :
    Transfer.Cluster.Letters.erase (live m n) (Sum.elim a b) = Sum.elim a 0 := by
  funext i
  cases i <;> simp [Transfer.Cluster.Letters.erase,live,Set.mem_range]

lemma action {v : Site} {y : ℂ} (h : Node (q v) (δ v) y) (hr : 0 ≤ y.re) :
    let w := loc (q v) (δ v) y
    w+δ v*q v*diff (q v) w=y := by
  dsimp only
  rw [diff,h.logarithm hr,add_sub_right_comm]
  exact h.eqn

lemma atEnd (F : Source U p f) (h : Admissible e C x.2.2) (out : Bool) :
    (locus F e x).atEnd out (home x.2.2 out) := by
  cases out
  · change q x.2.2 + δ x.2.2 * q x.2.2 * diff (q x.2.2) (q x.2.2) = q x.2.2
    simp [diff]
  exact action h.end_node (add_nonneg h.start.le h.length_pos.le)

lemma action_eq (F : Source U p f) (h : Admissible e C x.2.2) (i : Leg) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (locus F e x).clock (walk C x.2.2 true i t) = clock x.2.2 (piece C x.2.2 i) t :=
  action ((h.along i).node ht) ((h.along i).zone ht).2.le

end Hilbert16.Interior.Contour.Added
