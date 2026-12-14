module

public import Hilbert16.Realization.Moving.Active

@[expose] public section

/-! A common collar rate and prefactor on tests with one support
carrying the pointwise cost. The cost need not be continuous. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Defects CauchyGreen

variable {M K C X r d e : ℝ} {N : ℕ} {G : ℂ → ℂ}

def narrow (i : Fin (n+1)) : CauchyGreen.Band :=
  { D.band i with
    w := 4
    width := by norm_num
    strip := by
      intro z hz
      rw [D.outer] at hz
      have hs := (D.shape i).segment z.re (by linarith [hz.1])
      exact hz.2.trans_le ((div_le_iff₀ hs.turn.rate).mpr (by linarith [hs.large])) }

def steep (M : ℝ) := 8 * extent M
def multiple (M K r : ℝ) := r / collarFactor K (steep M) (1/64) (1/8)
def smallRate (M K r : ℝ) := min 1 (min (multiple M K r / 1024) (r / (factor K + 1))) / Real.exp 6
def decayRate (M K r : ℝ) :=
  min (smallRate M K r * (Real.sinh (Passage.fixedExponent M / 2) * Real.cos 1)) (multiple M K r / 1024)

lemma multiple_pos (M K : ℝ) (hr : 0 < r) : 0 < multiple M K r :=
  div_pos hr (collarFactor_pos _ _ _ _)

def budget (B C X r : ℝ) := Real.exp (X+2*C) + 2*(Maximum.correctionConstant *
  (Real.exp C * 1 * Real.exp (costShift (1/2) r)) * Real.exp B * (1+4))

def prefactor (B C X r : ℝ) := max (budget B C X r) (Real.exp (budget B C X r) + 2 *
  (Maximum.correctionConstant * (1 * Real.exp (costShift (1/2) r)) * Real.exp B * (1+4)))

structure Size (M K r C ε : ℝ) (i : Fin (n+1)) (d : ℝ) : Prop where
  left : 32768 ≤ Real.exp (L.realPath a b (prev i) d)
  large : ∀ u ≥ d, 64 ≤ L.realPath a b i u
  margin : ∀ u ≥ d, 32*ε ≤ L.realPath a b (prev i) u
  slope : ∀ u ≥ d, 100*(C+1) ≤ multiple M K r * L.targetWeight a b i u
  center : ∀ u ≥ d, 100*(C+1) ≤ Real.exp (Defects.exponent M (1/64) (1/8)*L.gapAt a b i u)
  gain : ∀ u ≥ d, 1024 ≤ Real.exp (Passage.fixedExponent M*L.realPath a b i u)

theorem uniform_decay (hi : i ≠ 0) (hM : D.M = M) (he : -B ≤ e) (hd : e ≤ d)
    (Q : Request M 2 U ε 1 K N) (hK : 2*extent M ≤ K) (H : L.Along a b M A (-e) 2 U ε N i 0)
    (hc : 0 ≤ C) (hr : 0 < r) (t : Term ℂ) (hF : Maximum.FlatRay G (D.scale (prev i)))
    (hsize : Size (L := L) (a := a) (b := b) M K r C ε i d)
    (hg : ∀ z ∈ D.zone (prev i), d ≤ z.re →
      ContDiffAt ℝ 1 G z ∧ ‖G z‖ ≤ Real.exp (C * L.reScale a b (prev i) z + X) ∧
      ‖dbar G z‖ ≤ t.bound (2*r) z ∧ (z ∈ t.support → D.Allowed (prev i) ε z (t.cost z)))
    (hw : ∀ z : ℂ, e ≤ z.re → ∀ W, D.Allowed (prev i) ε z W →
      ∃ Y, L.CostBounds a b M K (-e) (1/64) (1/8) (steep M) r 0 i z Y W) :
    0 < decayRate M K r ∧ ∀ z ∈ D.sector i, d+20 ≤ z.re →
      ‖G z‖ ≤ Real.exp (prefactor B C X r - decayRate M K r * L.junctionWeight a b i z.re) := by
  classical
  have hb : (D.narrow (prev i)).b ≤ d := by
    change (D.band (prev i)).b ≤ d
    rw [D.left]
    exact he.trans hd
  let P := (D.narrow (prev i)).cut d hb
  have hzone : P.W ⊆ D.zone (prev i) := (D.narrow (prev i)).narrowed d hb
  have hh (z) (hz : z ∈ P.W) := hg z (hzone hz) hz.1
  have hcost (z) (hz : z ∈ P.W) (ht : z ∈ t.support) := hw z (hd.trans hz.1) _ ((hh z hz).2.2.2 ht)
  have hshape : D.Shape (prev i) ε P.W {t} := by
    filter_upwards [far_mem _] with z hz u hu
    rw [Finset.mem_singleton] at hu
    subst u
    exact (hh z hz).2.2.2
  have hlist := hshape.list hi (-e)
  let E : CauchyGreen.Defects P.W G := {
    q := 1
    support := fun _ => t.support
    cost := fun _ z => r*t.cost z
    c := 1/2
    k := r
    hc := by norm_num
    hk := hr
    exponential := by
      intro _ z hz ht
      obtain ⟨Y,hY⟩ := hcost z hz ht
      rw [one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_left hY.exponential hr.le
    defect := by
      intro z hz
      simpa only [Fin.sum_univ_one,Term.bound,neg_mul,mul_assoc] using (hh z hz).2.2.1 }
  have hrep : Represents {t} r E := ⟨by simp [E],fun _ => ⟨t,Finset.mem_singleton_self _,rfl,rfl⟩⟩
  have hlog : P.f = L.path a b (prev i) := D.log _
  have hside : P.L = L.sideFn a b (prev i) A p := D.side _
  let J : P.Bounds G := {
    smooth := fun z hz => (hh z hz).1.contDiffWithinAt
    C := C
    C_nonneg := hc
    Bg := X
    Bfront := X
    growth := by
      intro z hz
      rw [hlog]
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (D.Z (prev i) z))
      rw [Z,Complex.norm_exp] at h
      exact (hh z hz).2.1.trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left h hc) _))
    boundary := by rw [hlog]; exact fun z hz _ => (hh z hz).2.1
    E := E
    dominates := by rw [hside]; exact hlist.dominates H Q D.exponent hr hrep Subset.rfl }
  let F : Expansion.Level := ⟨G,D.scale (prev i),Eventually.of_forall fun _ => (Real.exp_pos _).le,
    (D.collarData (prev i)).collars,G,0⟩
  let S : L.Passage a b i F := ⟨M,K,A,-e,2,U,ε,1,N,0,H,Q,p,D.exponent,P,hlog,hside,J,
    fun z hz => ⟨by rw [neg_neg]; exact hd.trans hz.1,(D.zone_sector _ (hzone hz)).2⟩,
    (eventually_ge_atTop (-B)).mono fun _ hu => (D.ray_bounds _ hu).2,{t},hlist,r,hr,hrep⟩
  have hS : S.Receding := by
    refine ⟨show - -e ≤ d by simpa only [neg_neg],hsize.left,hsize.large,hsize.margin,hsize.slope,
      hsize.center,hsize.gain,fun z hz _ ht => ?_⟩
    obtain ⟨Y,hY⟩ := hcost z hz ht
    exact ⟨Y,t.cost z,rfl,hY⟩
  have hJ : S.bounds.budget ≤ budget B C X r := by
    have h := J.prefactor_bound (b := -B) (w := 4) (he.trans hd) le_rfl
    change S.bounds.budget ≤ Real.exp (X+2*C) + 2*(Maximum.correctionConstant *
      (Real.exp C * (1:ℕ) * Real.exp (costShift (1/2) r)) * Real.exp (- -B) * (1+4)) at h
    simpa only [budget,neg_neg,Nat.cast_one] using h
  have hP : S.prefactor ≤ prefactor B C X r := by
    refine max_le_max hJ ?_
    change Real.exp S.bounds.budget + 2*(Maximum.correctionConstant *
      ((1:ℕ) * Real.exp (costShift (1/2) r)) * Real.exp (-d) * (1+4)) ≤ _
    rw [Nat.cast_one]
    have := Maximum.correctionConstant_nonneg
    gcongr
    linarith
  obtain ⟨ψ,hs⟩ := (D.motion i).wide
  rw [hM] at hs
  refine ⟨S.decay_pos,fun z hz hu => ?_⟩
  exact (hS.bound D (he.trans hd) le_rfl hK hs hF hu hz).trans
    (Real.exp_le_exp.mpr (sub_le_sub_right hP _))

end Hilbert16.Flags.Layout.TestPath
