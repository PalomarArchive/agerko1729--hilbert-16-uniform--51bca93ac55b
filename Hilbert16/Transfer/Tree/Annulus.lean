module

public import Hilbert16.Transfer.Tree.Data

@[expose] public section

/-! Annular domains for intermediate rows. At full depth the
domain is the whole zone. At every lower depth it contains
the rim needed for gluing and both collars of the transition. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}

def breadth (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) := |z.im| * L.rate a b i z.re

lemma breadth_mono (hu : -B ≤ z.re) (h : j ≤ i) : D.breadth j z ≤ D.breadth i z := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left (D.rate_lt h hu).le (abs_nonneg _)

lemma phase_lower (h : z ∈ D.sector i) : D.breadth i z/2 ≤ |(L.path a b i z).im| := by
  have ht := ((D.shape i).at_height h.1).turn
  have hi := (le_div_iff₀ ht.rate).mpr h.2.1
  have hm := (convex_Icc 0 _).mul_sub_le_image_sub_of_le_deriv
    ht.continuous (fun x hx => (ht.diff x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => ht.slope x (interior_subset hx)) 0 ⟨le_rfl,(abs_nonneg _).trans hi⟩
    _ ⟨abs_nonneg _,hi⟩ (abs_nonneg _)
  rw [ht.center,sub_zero,sub_zero,(D.shape i).phase_even h.1 hi,Layout.phase,point_re_im] at hm
  unfold breadth; linarith

lemma collar_breadth (hu : -B ≤ z.re) (he : ε ≤ 1) (hz : z ∈ L.goodCollar a b i ε) :
    1/4 ≤ D.breadth i z := by
  have hs := D.strip i z ⟨hu,hz.1,hz.2.1⟩
  have hd : 8 ≤ L.rate a b i z.re := by
    have ht := D.rates i _ hu
    change 8 ≤ _root_.deriv (L.realPath a b i) z.re
    linarith [ht.large,ht.lower]
  have hm : Real.cos (L.path a b i z).im ≤ 1/4 := by
    have he' := hz.2.2.2
    unfold Layout.cosine at he'
    by_contra! hx
    linarith [mul_lt_mul_of_pos_left hx (D.rate_pos i hu)]
  have hp := (cos_right_angle (abs_nonneg _) hz.2.1).1
  rw [Real.cos_abs] at hp
  unfold breadth
  linarith [hs.phase,Real.pi_gt_three]

lemma rim_breadth (hz : z ∈ D.rim i) : 1/4 ≤ D.breadth i z := by
  have hu := (D.zone_sector (prev i) hz.1).1
  let W := L.innerLevel a b i B 1 z.re
  have hl := D.levels i ⟨one_pos,le_rfl⟩
  have hw : 0 < W := hl.pos _ hu
  have ht : W ≤ |z.im| := le_of_not_ge fun h => hz.2 ⟨hu,h⟩
  let w := point z.re W
  have he : w.re = z.re := by simp [w]
  have hi : |w.im| = W := by simp [w,abs_of_pos hw]
  have hc : |w.im| = L.innerLevel a b i B 1 w.re := by rwa [he]
  have hc' := hl.edge w ⟨he.symm ▸ hu,hc.le⟩ hc
  refine (D.collar_breadth (by rwa [he]) le_rfl hc').trans ?_
  rw [breadth,breadth,he,hi]
  exact mul_le_mul_of_nonneg_right ht (D.rate_pos _ hu).le

def annulus (i : Fin (n+1)) := {z ∈ D.zone i | ∀ j, i < j → 1/4 ≤ D.breadth j z}

@[simp] lemma annulus_last : D.annulus (Fin.last n) = D.zone (Fin.last n) := by
  ext z
  exact ⟨And.left,fun h => ⟨h,fun j hj => ((Fin.le_last j).not_gt hj).elim⟩⟩

lemma rim_annulus (i) : D.rim i ⊆ D.annulus (prev i) := by
  intro z hz
  refine ⟨hz.1,fun j hj => (D.rim_breadth hz).trans (D.breadth_mono (D.zone_sector _ hz.1).1 ?_)⟩
  change i.val-1 < j.val at hj
  omega

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


def annulus (i : Fin (n+1)) (x : β) := (T.D x).annulus i

@[simp] lemma annulus_last : T.annulus (Fin.last n) = T.zone (Fin.last n) := funext fun _ => TestPath.annulus_last _

lemma annulus_zone (i k) : T.points k (T.annulus i) ≤ T.points k (T.zone i) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)

lemma rim_annulus (i k) : T.points k (T.rim i) ≤ T.points k (T.annulus (prev i)) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).rim_annulus i h.1)

variable [m.NeBot]

lemma collar_annulus_of (h : j ≤ i) (hs : i.val ≤ j.val+1) (k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.annulus j) := by
  have ht := (T.collar_zone i k he).trans (T.zone_le h k)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht] with x hx ht
  have hu := (T.back _ _).le.trans hx.2
  exact ⟨ht.1,fun a ha => ((T.D x.1).collar_breadth hu he.2 hx.1).trans
    ((T.D x.1).breadth_mono hu (by omega))⟩

lemma collar_annulus (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.collar i ε) ≤ T.points k (T.annulus i) :=
  T.collar_annulus_of le_rfl (by omega) k he

lemma child_annulus (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.collar i ε) ≤ T.points k (T.annulus (prev i)) :=
  T.collar_annulus_of (by unfold prev; exact Nat.sub_le _ _) (by change i.val ≤ i.val-1+1; omega) k he

end Hilbert16.Flags.Layout.Moving
