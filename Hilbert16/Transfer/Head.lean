module

public import Hilbert16.Transfer.Regular

@[expose] public section

/-! The leading logarithmic gap between two dependent scales
has no faster term than the leading child of the faster scale. -/

noncomputable section
open Filter Topology
namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}

def Head (c : Fin (n+1) → ℝ) (i : Fin (n+1)) := 0 < c i ∧ ∀ j > i, c j = 0

lemma head_child (h : L.dep i) : Head (L.coeff i) (L.child i) :=
  ⟨L.coeff_pos h,fun _ hj => by_contra fun h => hj.not_ge (L.coeff_le_child h)⟩

lemma head_difference [l.NeBot] (hi : L.dep i) (hj : L.dep j) (h : j < i) :
    L.child j ≤ L.child i ∧ ∃ r ≤ L.child i, Head (L.coeff i - L.coeff j) r := by
  obtain ⟨r,_,hr,h'⟩ := L.positive_difference hi hj h
  have ha := L.head_child hi
  have hb := L.head_child hj
  have ht : L.child j ≤ L.child i := by
    by_contra! hn
    rcases lt_trichotomy r (L.child j) with he | rfl | he
    · have hp := hb.1
      rw [h' _ he,ha.2 _ hn] at hp
      exact lt_irrefl _ hp
    · rw [ha.2 _ hn] at hr
      exact hb.1.not_ge hr.le
    · rw [ha.2 _ (hn.trans he),hb.2 _ he] at hr
      exact lt_irrefl _ hr
  have hs : r ≤ L.child i := by
    by_contra! hn
    rw [ha.2 _ hn,hb.2 _ (ht.trans_lt hn)] at hr
    exact lt_irrefl _ hr
  exact ⟨ht,r,hs,sub_pos.mpr hr,fun _ he => sub_eq_zero.mpr (h' _ he).symm⟩

def Buffers (A : ℝ) (c : Fin (n+1) → ℝ) := ∀ i, Head c i → (∑ j ∈ Finset.Iio i, |c j|) / A < c i

lemma eventually_buffers (c : Fin (n+1) → ℝ) : ∀ᶠ A in atTop, Buffers A c := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : Head c i
  · filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop ((∑ j ∈ Finset.Iio i, |c j|)/c i)]
      with A hA ht _
    rw [div_lt_iff₀ h.1] at ht
    rwa [div_lt_iff₀ hA,mul_comm]
  exact Eventually.of_forall fun _ ht => (h ht).elim

def GapBuffer (A : ℝ) := ∀ i j, Buffers A (L.coeff i - L.coeff j)

lemma gapBuffer : ∀ᶠ A in atTop, L.GapBuffer A :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_buffers _

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


variable (c : Fin (n+1) → ℝ) {S : Finset (Fin (n+1))}

lemma layer_split (h : ∀ j > i, c j = 0) (x) :
    T.layer c Finset.univ x = (c i:ℂ)*T.Z i x + T.layer c (Finset.Iio i) x := by
  unfold layer
  rw [← Finset.sum_insert (f := fun j => (c j:ℂ)*T.Z j x) (by simp : i ∉ Finset.Iio i)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have he : i < j := by simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hj; omega
  simp [h j he]

lemma layer_sub (d : Fin (n+1) → ℝ) (x) :
    T.layer (c-d) S x = T.layer c S x - T.layer d S x := by
  simp [layer,sub_mul,Finset.sum_sub_distrib]

lemma layer_large {C : ℝ} (hA : 0 < A) (h : Head c i) (hb : Buffers A c)
    (hG : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    Tendsto (fun x => (T.layer c Finset.univ x + G x).re) (T.points k (T.zone i)) atTop := by
  have hp := half_pos (sub_pos.mpr (hb _ h))
  refine tendsto_atTop_mono' _ ?_ ((T.re_large i k).const_mul_atTop hp)
  filter_upwards [T.action_lower c (ρ := c i) (d := (c i - (∑ j ∈ Finset.Iio i, |c j|)/A)/2) hA
    (by linarith [hb _ h]) hG] with x he
  rw [T.layer_split c h.2,add_assoc]
  exact he

lemma zone_le [m.NeBot] (hj : j ≤ i) (k) : T.points k (T.zone i) ≤ T.points k (T.zone j) := by
  rcases hj.eq_or_lt with rfl | h
  · rfl
  exact (T.sectors k i).trans (T.nested_sector h k)

lemma background_bound {M : ℝ} (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (hj : L.dep j) (k i) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.b x.1 j x.2‖ ≤ M := by
  filter_upwards [(T.anchor _ _).eventually hb,T.here _ _] with x h hx
  let D := T.D x.1
  exact h.bounded _ (D.sector_window (D.zone_sector _ hx.1)) _ hj

lemma log_rewrite (h : L.dep i) (x) :
    T.logScale i x = T.layer (L.coeff i) Finset.univ x + T.b x.1 i x.2 :=
  congrFun ((T.D x.1).dependent h) _

variable [m.NeBot] [l.NeBot] {r : Fin (n+1)} {M : ℝ}

theorem relative_gap (hA : 0 < A) (hgap : L.GapBuffer A) (hb : ∀ᶠ x in m, L.Holo B M (T.b x))
    (hr : L.dep r) (hj : L.dep j) (h : j < r) (hi : L.child r ≤ i) (k) :
    Tendsto (fun x => (T.logScale r x).re - (T.logScale j x).re) (T.points k (T.zone i)) atTop := by
  obtain ⟨_,u,hu,he⟩ := L.head_difference hr hj h
  let G := fun x : β × ℂ => T.b x.1 r x.2 - T.b x.1 j x.2
  have ht : ∀ᶠ x in T.points k (T.zone u), ‖G x‖ ≤ M+M := by
    filter_upwards [T.background_bound hb hr k u,T.background_bound hb hj k u] with x h h'
    exact (norm_sub_le _ _).trans (add_le_add h h')
  have H := (T.layer_large _ hA he (hgap r j) ht).mono_left (T.zone_le (hu.trans hi) k)
  refine H.congr' (Eventually.of_forall fun x => ?_)
  simp only [T.log_rewrite hr,T.log_rewrite hj,T.layer_sub]
  simp only [G,Complex.sub_re,Complex.add_re]
  ring

lemma relative_modulus (hA : 0 < A) (hgap : L.GapBuffer A) (hb : ∀ᶠ x in m, L.Holo B M (T.b x))
    (hr : L.dep r) (hj : L.dep j) (h : j < r) (hi : L.child r ≤ i) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.zone i), T.modulus j x ≤ δ*T.modulus r x := by
  filter_upwards [(T.relative_gap hA hgap hb hr hj h hi k).eventually_ge_atTop (-Real.log δ)] with x hx
  unfold modulus
  rw [← Real.exp_log hd,← Real.exp_add,Real.exp_le_exp]
  linarith

end Hilbert16.Flags.Layout.Moving
