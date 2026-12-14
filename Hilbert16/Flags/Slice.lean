module

public import Hilbert16.Flags.CapJets
public import Hilbert16.Flags.Holomorphic

@[expose] public section

/-!
# Jets on lines through strip points

A slice differentiates in a fixed direction at each sample.
In particular vertical and real derivatives use the same induction.
-/

open Filter Asymptotics Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β γ : Type*} {g : Filter β} {q : Filter γ} {t : γ → ℝ}
  {w x d : β → ℝ} {m : ℕ}

theorem ofReal_bigO (f : β → ℝ) (g : Filter β) : (fun a => (f a : ℂ)) =O[g] f :=
  IsBigO.of_bound' (Eventually.of_forall fun _ => (norm_real _).le)

theorem exp_line_deriv (z e : ℂ) (u : ℝ) (k : ℕ) :
    iteratedDeriv k (fun v : ℝ => Complex.exp (z + e * (v-u))) =
      fun v : ℝ => e^k * Complex.exp (z + e*(v-u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext v
    have hh := ((((ofRealCLM.hasFDerivAt (x := v)).hasDerivAt.sub_const (u:ℂ)).const_mul e).const_add z).cexp
    have hd := (hh.const_mul (e^k)).deriv
    simp only [ofRealCLM_apply, ofReal_one, mul_one] at hd
    rw [hd,pow_succ]
    ring

namespace Vertical

variable {F : VPath β} {G : VPath γ} {r : γ → β × ℝ}

theorem exp_order (h : Vertical g w F x d) (hw : Width g w d) :
    (fun p => Complex.exp (sample F p)) =O[slab g w] (fun p => Real.exp (x p.1)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(h.exp_norm_ratio hw).eventually (gt_mem_nhds one_lt_two)] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hp.le

theorem exp_jet (h : Vertical g w F x d) (hw : Width g w d) (hx : Tendsto x g atTop)
    (hr : Tendsto r q (slab g w)) (hj : LogJet m q t G (fun a => x (r a).1))
    (he : ∀ a, G a (t a) = sample F (r a)) :
    LogJet m q t (fun a v => Complex.exp (G a v)) (fun a => Real.exp (x (r a).1)) := by
  refine hj.exp (hx.comp (slab_fst.comp hr)) ?_
  exact ((h.exp_order hw).comp_tendsto hr).congr_left fun a => congrArg Complex.exp (he a).symm

theorem tower_jet (h : Vertical g w F x d) (hw : Width g w d) (hx : Tendsto x g atTop)
    (hr : Tendsto r q (slab g w)) (hj : LogJet m q t G (fun a => x (r a).1))
    (he : ∀ a, G a (t a) = sample F (r a)) (k : ℕ)
    (hwt : Width g w (fun a => towerValue k (x a) * (towerRate k (x a)*d a))) :
    LogJet m q t (fun a v => complexTower k (G a v)) (fun a => towerValue k (x (r a).1)) := by
  induction k with
  | zero =>
    exact (h.exp_jet hw hx hr hj he).square_bound
      ((Real.tendsto_exp_atTop.comp hx).comp (slab_fst.comp hr))
  | succ k ih =>
    let V := fun a => towerValue k (x a)
    let D := fun a => V a * (towerRate k (x a) * d a)
    have hv : Tendsto V g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp hx)
    have hh : (Real.exp ∘ V)*D =
        (fun a => towerValue (k+1) (x a) * (towerRate (k+1) (x a)*d a)) := by
      ext a
      simp only [Pi.mul_apply,comp_apply,V,D,towerValue_succ,towerRate_succ]
      ring
    rw [← hh] at hwt
    have hd := hwt.mono (littleO_mul_grows D (Real.tendsto_exp_atTop.comp hv)).isBigO
    have hh := (h.tower hx k hd).exp_jet hd hv hr (ih hd) (fun a => congrArg (complexTower k) (he a))
    simpa only [complexTower,iterate_succ_apply',towerValue_succ] using hh

end Vertical

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {R : L.Ray g}
  {i : Fin (n+1)}

structure Slice (R : L.Ray g) (w : β → ℝ) (q : Filter γ) where
  samplePt : γ → β × ℝ
  far : Tendsto samplePt q (slab g w)
  time : γ → ℝ
  direction : ℂ

namespace Slice

variable (S : R.Slice w q)

def idx (a : γ) := (S.samplePt a).1
def atPt (a : γ) := point (R.height (S.idx a)) (S.samplePt a).2
def line (a : γ) (v : ℝ) := S.atPt a + S.direction * ((v:ℂ) - S.time a)

@[simp] theorem line_time (a : γ) : S.line a (S.time a) = S.atPt a := by simp [line]

theorem tends : Tendsto S.idx q g := slab_fst.comp S.far

def path (i : Fin (n+1)) : VPath γ :=
  fun a v => L.path (R.anchor (S.idx a)) (R.test (S.idx a)) i (S.line a v)

def test (i : Fin (n+1)) : VPath γ := fun a v => R.test (S.idx a) i (S.line a v)

def slow (i : Fin (n+1)) : VPath γ :=
  fun a v => L.slow i (R.anchor (S.idx a)) * Complex.exp (S.line a v)

def fast (i : Fin (n+1)) : VPath γ :=
  fun a v => L.eta i (R.anchor (S.idx a)) * Complex.exp (S.path (L.cap i) a v)

theorem path_time (i : Fin (n+1)) (a : γ) : S.path i a (S.time a) = sample (R.P i) (S.samplePt a) := by
  simp only [path,line_time]; rfl

theorem slow_time (i : Fin (n+1)) (a : γ) : S.slow i a (S.time a) = sample (R.cX i) (S.samplePt a) := by
  simp only [slow,line_time]; rfl

theorem fast_time (i : Fin (n+1)) (a : γ) : S.fast i a (S.time a) = sample (R.cY i) (S.samplePt a) := by
  simp only [fast,path_time]; rfl

theorem rule (i : Fin (n+1)) (a : γ) (v : ℝ) :
    S.path i a v = L.rule (R.anchor (S.idx a)) i (S.test i a v) (S.line a v)
      (fun j => S.path j a v) := L.path_rule ..

theorem norm_slow (i : Fin (n+1)) (a : γ) : ‖S.slow i a (S.time a)‖ = ‖R.X i (S.idx a)‖ := by
  simp [slow,atPt,Complex.norm_exp,X,abs_of_pos (Real.exp_pos _)]

theorem slow_jet (m : ℕ) (i : Fin (n+1)) : Jet m q S.time (S.slow i) (R.X i ∘ S.idx) 1 := by
  have hs (a : γ) : ContDiffAt ℝ m (S.line a) (S.time a) :=
    contDiffAt_const.add (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.sub contDiffAt_const))
  refine ⟨Eventually.of_forall fun a => contDiffAt_const.mul (hs a).cexp,fun k _ => ?_⟩
  refine IsBigO.of_bound ‖S.direction^k‖ (Eventually.of_forall fun a => ?_)
  have hh : jet S.time (S.slow i) k a = S.direction^k * S.slow i a (S.time a) := by
    unfold jet slow line
    rw [iteratedDeriv_const_mul_field,exp_line_deriv]
    ring
  simp only [hh,norm_mul,norm_slow,cost,Pi.one_apply,one_pow,mul_one,comp_apply,le_refl]

end Slice
end Layout.Ray
end Hilbert16.Flags
