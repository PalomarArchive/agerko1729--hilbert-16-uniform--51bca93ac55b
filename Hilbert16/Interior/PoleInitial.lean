module

public import Hilbert16.Interior.FarAnnulus
public import Hilbert16.Interior.PoleScale

@[expose] public section

/-!
# Uniform initial charts, prior to the pole-free box induction

The formula for a far annulus has independent time units
and small state corrections. A comparable bin gives a
rational field of degree at most one higher with a guard
on the larger unit disc. The center lines are treated as
part of the boundary.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {m : ℕ} {ε : ℝ}

structure Initial (m : ℕ) (accuracy : ℝ) where
  small : ℝ
  positive : 0 < small
  limit : small ≤ 1/2
  book : Preparation m small
  H : ℝ
  one : 1 ≤ H
  inverse : H⁻¹ ≤ small
  centers : Finset ℝ
  near : ∀ u s, 0 < u → Comparable H u s → 0 < s ∧ ∃ t ∈ centers, |u/s-t| < width H/2
  far : ∀ (F : Choice m) (v : Choice.Input m), v ∈ Metric.closedBall (Choice.defaultAt m) (2*small) →
    F.bottom v ≠ 0 ∧ AnalyticAt ℂ F.shape v ∧ ‖F.shape v-1‖ < accuracy ∧ ‖F.variation v‖ < accuracy

theorem initial (m : ℕ) (he : 0 < ε) : Nonempty (Initial m ε) := by
  obtain ⟨δ,hd,h⟩ := Choice.uniform_shape m he
  let a := min (1/2) (δ/2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos hd)
  have hu : a ≤ 1/2 := min_le_left ..
  have hv : 2*a ≤ δ := by linarith [show a ≤ δ/2 from min_le_right ..]
  obtain ⟨L⟩ := preparation m ha (show a ≤ 1 by linarith)
  have hb : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr (by linarith)
  obtain ⟨S,hS⟩ := bins hb
  exact ⟨⟨a,ha,hu,L,a⁻¹,hb,by simp,S,hS,fun F v hv' => h F v (Metric.closedBall_subset_closedBall hv hv')⟩⟩

variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε}

def Slice.num (B : Slice p I A) (r : Ray m) (x : ℝ) :=
  r.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (velocity B.roots x)

def Slice.den (B : Slice p I A) (r : Ray m) (x : ℝ) := r.translated (specialize p.1 x) (B.roots x)

def Slice.isNearest (B : Slice p I A) (r : Ray m) (x u : ℝ) :=
  ∀ j : Fin B.degree.val, u ≤ ‖(u:ℂ)-r.poleAt (B.roots x) (index B.degree j)‖

def Slice.scale (_B : Slice p I A) (r : Ray m) (j : Test m) (x : ℝ) :=
  (j.radius A r).eval p (A.clock p x)

theorem Slice.zero_num (B : Slice p I A) (r : Ray m) {x : ℝ} (hx : x ∈ I)
    (he : ε ≤ 1) (hz : rawNum A p r x = 0) : ∀ y ∈ I, B.num r y = 0 := by
  intro y hy
  funext i
  apply (B.zero hy he (.num r i)).mpr
  apply (B.zero hx he (.num r i)).mp
  rw [← B.agrees hx,Label.run_eq,show A.bare p x (.num r i) = 0 from congrFun hz i,zero_mul]

namespace Initial

variable (W : Initial m ε) {A : Code m W.small} (B : Slice p I A)

inductive Mode (m : ℕ) (S : Finset ℝ)
  | center
  | constant
  | box (test : Test m) (bin : ↥S)
  | annulus (i : Fin (m+1)) (large : Fin (m+1) → Bool)
  deriving Fintype

def fits (r : Ray m) (x u : ℝ) : Mode m W.centers → Prop
  | .center => u = 0
  | .constant => 0 < u ∧ rawNum A p r x = 0
  | .box j t => 0 < u ∧ Comparable W.H u (B.scale r j x) ∧ |u/B.scale r j x-t.val| < width W.H/2
  | .annulus i l => 0 < u ∧ Far A p r x u W.H i l

theorem classify {x y : ℝ} (hx : x ∈ I) :
    ∃ (r : Ray m) (l : Mode m W.centers),
      let u := r.offset (B.roots x) y
      B.isNearest r x u ∧ W.fits B r x u l := by
  obtain ⟨r,hr,h⟩ := nearest B.degree (B.roots x) y
  let u := r.offset (B.roots x) y
  have hu : 0 ≤ u := by rw [show u = _ from hr]; exact abs_nonneg _
  rcases hu.eq_or_lt with hu|hu
  · exact ⟨r,.center,h,hu.symm⟩
  rcases split (B.region hx) hu W.one r with h₀|⟨j,hj⟩|⟨i,l,hi⟩
  · exact ⟨r,.constant,h,hu,h₀⟩
  · obtain ⟨_,t,ht,hv⟩ := W.near _ _ hu hj
    exact ⟨r,.box j ⟨t,ht⟩,h,hu,hj,hv⟩
  exact ⟨r,.annulus i l,h,hu,hi⟩

theorem box {r : Ray m} {x u : ℝ} (hx : x ∈ I) (hn : B.isNearest r x u) {j : Test m} {t : ↥W.centers}
    (h : W.fits B r x u (.box j t)) :
    let s := B.scale r j x
    0 < s ∧ |state s t.val (width W.H) u| < 1/2 ∧ poly (B.den r x) (↑(s*t.val)) ≠ 0 ∧
      Guard (denominatorAt (B.den r x) (↑(s*t.val)) (↑(s*width W.H))) := by
  have hs := (W.near _ _ h.1 h.2.1).1
  exact ⟨hs,state_bound (width_pos W.one) h.2.2,comparable_guard (B.moving.factor x hx)
    hs W.one h.2.1 h.2.2 r hn⟩

theorem annulus {r : Ray m} {x u : ℝ} (hx : x ∈ I) {i l}
    (h : W.fits B r x u (.annulus i l)) :
    let F := Choice.mk r B.degree i l
    let v := F.physical A p x u
    poly (B.num r x) u / poly (B.den r x) u = (F.leadingRatio A).eval p (A.clock p x) u * F.shape v ∧
      v ∈ Metric.closedBall (Choice.defaultAt m) W.small ∧
      F.bottom v ≠ 0 ∧ AnalyticAt ℂ F.shape v ∧ ‖F.shape v-1‖ < ε ∧ ‖F.variation v‖ < ε := by
  let F := Choice.mk r B.degree i l
  have hv := F.physical_inside (B.region hx) h.1 (zero_lt_one.trans_le W.one) le_rfl W.inverse h.2
  exact ⟨F.annulus B hx h.1 (zero_lt_one.trans_le W.one) rfl h.2,hv,
    W.far _ _ (Metric.closedBall_subset_closedBall (by linarith [W.positive]) hv)⟩

end Initial
end Hilbert16.Interior.Poles

