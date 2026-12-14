module

public import Hilbert16.Interior.BaseGerm
public import Hilbert16.Interior.Euler

@[expose] public section

/-! # Rational monomials times nonvanishing analytic units -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base

variable {α X : Type} {F : Setting α X}

def power (q : ℚ) (z : ℂ) : ℂ := ↑(‖z‖^(q:ℝ))

theorem analytic_power (q : ℚ) {z : ℂ} (h : z ≠ 0) : AnalyticAt ℝ (power q) z := by
  have hh : AnalyticAt ℝ Complex.normSq z :=
    ((Complex.reCLM.analyticAt z).mul (Complex.reCLM.analyticAt z)).add
      ((Complex.imCLM.analyticAt z).mul (Complex.imCLM.analyticAt z))
  have hq := (Euler.analytic_power ((q:ℝ)/2) (Complex.normSq_pos.mpr h)).comp hh
  refine ((Complex.ofRealCLM.analyticAt _).comp hq).congr (.of_forall fun w => ?_)
  change (↑(Complex.normSq w ^ ((q:ℝ)/2)) : ℂ) = power q w
  rw [← Complex.sq_norm,← Real.rpow_natCast_mul (norm_nonneg _)]
  unfold power
  norm_num
  ring_nf

def Form (F : Setting α X) (z : X → ℂ) : Prop :=
  ∃ (t : Term α) (u : X → ℂ) (v : ℂ), Germ F u v ∧ v ≠ 0 ∧ ∀ᶠ x in F.filter, z x = value F t x * u x

variable {z u : X → ℂ} {a b : ℂ}

theorem Germ.mul (h : Germ F z a) (k : Germ F u b) : Germ F (fun x => z x*u x) (a*b) :=
  (h.pair k).comp (g := fun p : ℂ × ℂ => p.1*p.2) (analyticAt_fst.mul analyticAt_snd)

theorem Germ.add (h : Germ F z a) (k : Germ F u b) : Germ F (fun x => z x+u x) (a+b) :=
  (h.pair k).comp (g := fun p : ℂ × ℂ => p.1+p.2) (analyticAt_fst.add analyticAt_snd)

theorem Germ.form (h : Germ F z a) (ha : a ≠ 0) : Form F z :=
  ⟨⟨fun _ _ => 1,0⟩,z,a,h,ha,.of_forall fun _ => by simp [value,Term.eval]⟩

namespace Form

theorem congr (h : Form F z) (he : ∀ᶠ x in F.filter, z x = u x) : Form F u := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  exact ⟨t,f,p,hp,hn,(hz.and he).mono fun _ h => h.2.symm.trans h.1⟩

theorem term (F : Setting α X) (t : Term α) : Form F (value F t) :=
  ⟨t,_,1,Germ.const F 1,one_ne_zero,.of_forall fun _ => (mul_one _).symm⟩

theorem parameter (F : Setting α X) (g : α → ℝ → ℂ) :
    Form F (fun x => g (F.parameter x) (F.reference x)) :=
  (term F ⟨g,0⟩).congr (.of_forall fun _ => by simp [value,Term.eval])

theorem const (F : Setting α X) (w : ℂ) : Form F (fun _ => w) := parameter F (fun _ _ => w)

theorem clock (F : Setting α X) : Form F (fun x => (F.clock x:ℂ)) :=
  (term F ⟨fun _ _ => 1,1⟩).congr (.of_forall fun _ => by simp [value,Term.eval])

theorem mul (h : Form F z) (k : Form F u) : Form F (fun x => z x*u x) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  obtain ⟨s,g,q,hq,hm,hu⟩ := k
  refine ⟨⟨fun p r => t.coefficient p r*s.coefficient p r,t.weight+s.weight⟩,
    _,_,hp.mul hq,mul_ne_zero hn hm,?_⟩
  filter_upwards [hz,hu,F.positive] with x hx hy hh
  simp only [hx,hy,value,Term.eval,Rat.cast_add,Real.rpow_add hh,Complex.ofReal_mul]
  ring

theorem inv (h : Form F z) : Form F (fun x => (z x)⁻¹) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  refine ⟨⟨fun p r => (t.coefficient p r)⁻¹,-t.weight⟩,_,_,
    hp.comp (g := Inv.inv) (analyticAt_id.inv hn),inv_ne_zero hn,?_⟩
  filter_upwards [hz,F.positive] with x hx hh
  simp [hx,value,Term.eval,Real.rpow_neg hh.le,mul_comm]

theorem div (h : Form F z) (k : Form F u) : Form F (fun x => z x/u x) := by
  simpa [div_eq_mul_inv] using h.mul k.inv

theorem pow (h : Form F z) (n : ℕ) : Form F (fun x => z x^n) := by
  induction n with
  | zero => simpa using const F 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem absPower (h : Form F z) (q : ℚ) : Form F (fun x => power q (z x)) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  refine ⟨⟨fun p r => power q (t.coefficient p r),t.weight*q⟩,_,_,
    hp.comp (analytic_power q hn),?_,?_⟩
  · unfold power
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) (q:ℝ)).ne'
  filter_upwards [hz,F.positive] with x hx hh
  simp only [hx,value,Term.eval,power,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hh _),Rat.cast_mul,Real.rpow_mul hh.le,
    ← Complex.ofReal_mul]
  congr 1
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.mul_rpow (norm_nonneg _) (by positivity)]

theorem norm (h : Form F z) : Form F (fun x => (‖z x‖:ℂ)) := by
  simpa [power] using h.absPower 1

theorem bounded (h : Form F z) {C : ℝ} (hc : ∀ᶠ x in F.filter, ‖z x‖ ≤ C) :
    ∃ w, Germ F z w := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  have hpos := norm_pos_iff.mpr hn
  have hh := hp.limit.norm.eventually (eventually_gt_nhds (half_lt_self hpos))
  have hb : ∀ᶠ x in F.filter, ‖value F t x‖ ≤ C/(‖p‖/2) := by
    filter_upwards [hh,hz,hc] with x h he hg
    rw [he,norm_mul] at hg
    exact (le_div_iff₀ (half_pos hpos)).mpr ((mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans hg)
  obtain ⟨w,hw⟩ := Germ.boundedTerm hb
  exact ⟨_,(hw.mul hp).congr (hz.mono fun _ h => h.symm)⟩

end Form
end Hilbert16.Interior.Base

