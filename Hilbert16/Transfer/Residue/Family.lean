module

public import Hilbert16.Transfer.Residue.Error

@[expose] public section

/-! Extract a finite collection of principal parts from the
actual nonlinear transfer. Terms involving a fixed pole do
not depend on which other charges were selected. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}

def poleTerm (s : Node) (w : List I) (u : ℂ × Y) := F.amp w u.2 * part s.1 s.2 u.1 (L.costs w)
def pole (s : Node) (u : ℂ × Y) := ∑' w, F.poleTerm s w u
def keep (S : Finset Node) (x : (ℂ × ℂ) × Y) :=
  ∑ s ∈ S, F.pole s (x.1.1,x.2)*kernel (basis s) x.1

def Protected (G : Cost F.A) (a : Charge) (c : ℂ) := ∀ w : List I,
  G.Safe a c (L.costs w) ∧ Spread F.A c (L.costs w)

lemma scale (G : Cost F.A) (hy : y ∈ J) (w : List I) {C : ℝ} (hC : 0 ≤ C) {v : ℂ}
    (hv : ‖v‖ ≤ C*G.norming (Rates.order (L.costs w))) :
    ‖F.amp w y * v‖ ≤ (C*G.constant)*F.B.weightOf w := by
  have he : Rates.order (L.costs w) = w.length := by simp [Rates.order,Letters.costs]
  have hp := G.one
  rw [he] at hv
  rw [norm_mul]
  calc
    _ ≤ ‖F.amp w y‖*(C*(G.constant*(F.M^w.length/w.length.factorial))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (G.upper F.B.large _) hC)) (norm_nonneg _)
    _ = (C*G.constant)*(‖F.amp w y‖*(F.M^w.length/w.length.factorial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.amp_bound hy w) (by positivity)

lemma cone_term {T : ℝ} (hy : y ∈ J) (w : List I) (ht : Cone c z F.A T (L.costs w)) :
    ‖F.amp w y*kernel (L.costs w) (c,z)‖ ≤ F.B.weightOf w := by
  have he := ht.factorial (d := 0) (fun a ha => (mul_nonneg ht.axis (norm_nonneg _)).trans (ht.angle a ha))
  have hi : ‖kernel (L.costs w) (c,z)‖ ≤ margin F.A ^ w.length / w.length.factorial := by
    simpa [Letters.costs] using he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hi.trans ?_) (norm_nonneg _)).trans (F.amp_bound hy w)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (margin_pos _).le F.B.large _) (by positivity)

theorem cone_analytic {D : Set (ℂ × ℂ)} (ho : IsOpen D)
    (hc : ∀ x ∈ D, ∃ T, ∀ w, Cone x.1 x.2 F.A T (L.costs w)) :
    AnalyticOnNhd ℂ F.endpt (D ×ˢ J) := by
  have eq : F.endpt = fun x => ∑' w, F.amp w x.2*kernel (L.costs w) x.1 := funext F.eq_sum
  rw [eq]
  refine AnalyticSeries.on_open (ho.prod F.openJ) F.B.summable
    (fun w x hx => ((F.amp_hol hx.2 w).comp analyticAt_snd).mul ((entire _ _).comp analyticAt_fst)) ?_
  intro w x hx
  obtain ⟨_,ht⟩ := hc _ hx.1
  exact F.cone_term hx.2 w (ht w)

variable {F} {G : Cost F.A} {S : Finset Node}

lemma Protected.term (h : F.Protected G s.1 c) (hy : y ∈ J) (w : List I) :
    AnalyticAt ℂ (F.poleTerm s w) (c,y) ∧
      ‖F.poleTerm s w (c,y)‖ ≤ (s.2.factorial*G.constant)*F.B.weightOf w := by
  obtain ⟨ha,he⟩ := Cost.project (h w).1 (h w).2 s.2
  exact ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),
    F.scale G hy w (by positivity) he⟩

theorem Protected.sums (h : F.Protected G s.1 c) (hy : y ∈ J) :
    HasSum (fun w => F.poleTerm s w (c,y)) (F.pole s (c,y)) :=
  ((F.B.summable.mul_left _).of_norm_bounded fun w => (h.term hy w).2).hasSum

theorem Protected.bound (h : F.Protected G s.1 c) (hy : y ∈ J) :
    ‖F.pole s (c,y)‖ ≤ s.2.factorial*G.constant*∑' w,F.B.weightOf w :=
  (h.sums hy).norm_le_of_bounded (F.B.summable.hasSum.mul_left _) fun w => (h.term hy w).2

theorem analytic_pole (h : ∀ᶠ u in 𝓝 c, F.Protected G s.1 u) (hy : y ∈ J) :
    AnalyticAt ℂ (F.pole s) (c,y) := by
  obtain ⟨D,hD,ho,hc⟩ := mem_nhds_iff.mp h
  have ha : AnalyticOnNhd ℂ (F.pole s) (D ×ˢ J) := AnalyticSeries.on_open (ho.prod F.openJ)
    (F.B.summable.mul_left (s.2.factorial*G.constant))
    (fun w _ hp => ((hD hp.1).term hp.2 w).1) (fun w _ hp => ((hD hp.1).term hp.2 w).2)
  exact ha _ ⟨hc,hy⟩

theorem residue_estimate {d T : ℝ} (hy : y ∈ J) (ht : ∀ w, Cone c z F.A T (L.costs w))
    (h : ∀ w, Select G S c z d (L.costs w)) : ‖F.endpt ((c,z),y)-F.keep S ((c,z),y)‖ ≤
      (G.constant*∑' w,F.B.weightOf w)*Real.exp (-d/2) := by
  have he := (F.B.summable.of_norm_bounded fun w => F.cone_term hy w (ht w)).hasSum
  rw [← F.eq_sum ((c,z),y)] at he
  have hp (s) (hs : s ∈ S) : F.Protected G s.1 c := fun w => ⟨(h w).safe _ hs,(ht w).spread⟩
  have ha : HasSum (fun w => ∑ s ∈ S, F.poleTerm s w (c,y)*kernel (basis s) (c,z)) (F.keep S ((c,z),y)) :=
    hasSum_sum (fun s hs => ((hp _ hs).sums hy).mul_right (kernel (basis s) (c,z)))
  have hh : HasSum (fun w => F.amp w y * error S c z (L.costs w)) (F.endpt ((c,z),y)-F.keep S ((c,z),y)) := by
    simpa only [error,mul_sub,Finset.mul_sum,poleTerm,Residue.term,mul_assoc] using he.sub ha
  have hu (w) := F.scale G hy w (Real.exp_pos _).le ((h w).error_bound (ht w))
  exact (hh.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hu).trans_eq (by ring)

end Family
end Hilbert16.Transfer.Cluster

