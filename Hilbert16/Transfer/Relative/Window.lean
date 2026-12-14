module

public import Hilbert16.Transfer.Relative.Approx

@[expose] public section

/-! A bounded ordinary parameter box lets one choose the
truncation radius before the test. Each lower level has
room to double the Gevrey base. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}


def Window (t : Fin (n+1)) (C : ℝ) := 0 < C ∧ ∀ y ∈ J,
  2*(P.σ/P.ρ)*Real.exp (P.shift t y).re ≤ C

def smoothAt (t q : Fin (n+1)) (δ : ℝ) (G : ℕ → Y → ℂ) (x : Point n Y) :=
  approx (δ*‖x.1 t‖) G (P.slopeAt t q x,x.2)

omit [m.NeBot] in
lemma smooth_eq (x : β × ℂ) (G : ℕ → Y → ℂ) :
    T.eval ord (P.smoothAt t q δ G) x =
      approx (δ*T.modulus t x) G (T.eval ord (P.slopeAt t q) x,ord x) := by rw [T.modulus_eq]; rfl

variable {P} (ht : P.Saturated t) (hB : P.Window t B')
  (h : T.Inputs bg J K ord) (hs : P.Prepared A) (hi : i < r) (hq : q ≤ i)
include ht hB h hs hi hq

lemma Saturated.window : ∀ᶠ x in T.points 0 (T.annulus i),
    ‖T.eval ord (P.slopeAt t q) x‖*T.modulus t x ≤ B' := by
  have ha := div_pos P.slow P.rate
  have hh := (ht.unitAt h hs hi hq).value.norm.eventually_le_const
    (by rw [Complex.norm_real,Real.norm_of_nonneg ha.le]; linarith : ‖((P.σ/P.ρ:ℝ):ℂ)‖ < 2*(P.σ/P.ρ))
  filter_upwards [hh,(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx hy
  change ‖T.eval ord (P.unitAt q) x * Complex.exp (P.shift t (ord x))/T.Z t x‖ * _ ≤ _
  rw [norm_div,norm_mul,Complex.norm_exp,← T.modulus_eq,div_mul_cancel₀ _ (show T.modulus t x ≠ 0 from Real.exp_ne_zero _)]
  exact (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans (hB.2 _ (h.subset hy))

end SmallSlope
end Hilbert16.Flags.Layout

namespace Hilbert16.Transfer.Relative
open Gevrey
variable {K B δ : ℝ} {n : ℕ}

structure Room (K B δ : ℝ) (n : ℕ) : Prop where
  base : 0 ≤ K
  bound : 0 < B
  pos : 0 < δ
  small : 2^(n+1)*(K*B)*δ ≤ 1/4

lemma room (hk : 0 ≤ K) (hb : 0 < B) (n : ℕ) : ∃ δ, Room K B δ n := by
  let d := 2^(n+1)*(K*B)
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨1/(4*(d+1)),hk,hb,by positivity,?_⟩
  change d*(1/(4*(d+1))) ≤ _
  rw [mul_one_div,div_le_iff₀ (by positivity)]
  linarith

variable (h : Room K B δ n)
include h

lemma Room.both : K*(2*B)*δ ≤ 1/4 := by
  have hp : (2:ℝ) ≤ 2^(n+1) := by rw [pow_succ]; linarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ)≤2)]
  linarith only [h.small,mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg h.base h.bound.le) h.pos.le)]

lemma Room.one : K*B*δ ≤ 1/4 := by linarith [h.both]

lemma Room.next {m : ℕ} (hm : m+1=n) : Room (2*K) B δ m := by
  refine ⟨mul_nonneg zero_le_two h.base,h.bound,h.pos,?_⟩
  rw [hm]
  have he := h.small
  rw [pow_succ] at he
  linarith only [he]

end Hilbert16.Transfer.Relative
