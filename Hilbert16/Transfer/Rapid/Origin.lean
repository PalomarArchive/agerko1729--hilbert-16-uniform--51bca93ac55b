module

public import Hilbert16.Transfer.Rapid.Jet

@[expose] public section

/-! The zero charge needs no separation between nonzero
charges, even at positive rational slopes. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

lemma origin_guard (hc : Escape c) (w : List I) :
    Guard (base ω 0/1) (span ω 0 0) c (label ω 0 0) (L.costs w) := by
  let R := P.toLayers
  have hh := hc.far P.pos (L.costs w) 0 0
  rcases hc with hc|hc
  swap
  · exact R.rect (separate_im (show (1:ℝ) ≤ |c.im| by linarith) _ _) one_pos le_rfl hh le_rfl le_rfl
  have hb := base_one P.pos one_pos le_rfl 0
  refine ⟨hb,fun k hk hu ⟨b,hk',hv⟩ => ?_⟩
  split_ifs with h
  swap
  · by_contra! he
    exact h ((R.short hk hu (fun s hs => hh s (hk.subset hs))
      (fun v hv => by simpa only [mul_one] using (he v hv).le)).trans (steps_le P.pos le_rfl le_rfl))
  obtain ⟨s,rfl,hs⟩ := R.mem (hk.subset hk')
  refine ⟨_,hk',?_⟩
  let a := s.charge ω
  let b := label ω 0 0
  have ht := (le_abs_self _).trans (re_distance (c := c) a b)
  have h₁ : mass a ≤ (s.degree:ℝ)+1 := mass_bound
  have h₂ := mass_bound (ω := ω) (i := 0) (j := 0)
  change mass a+mass b ≤ distance c a b*(base ω 0/1)
  have hp := P.pos
  change ω*s.slow - ω*↑(0:ℕ) + ((s.degree:ℝ)-↑(0:ℕ))*c.re ≤ distance c a b at ht
  simp only [Nat.cast_zero,mul_zero,sub_zero] at ht h₂
  change mass b ≤ 0+1 at h₂
  by_cases he : s.degree = 0
  · have hu : 1 ≤ (s.slow:ℝ) := by
      exact_mod_cast (show 1 ≤ s.slow by
        by_contra h'; apply hv; simp [State.charge,he,show s.slow=0 by omega])
    have hm : ω ≤ distance c a b := by
      rw [he,Nat.cast_zero,zero_mul,add_zero] at ht
      exact (le_mul_of_one_le_right P.pos.le hu).trans ht
    have hn : 3 ≤ distance c a b*(base ω 0/1) := by
      rw [div_one,base,Nat.cast_zero,mul_zero,zero_add,← mul_div_assoc,le_div_iff₀ (lt_min one_pos P.pos),mul_comm 3]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hm) (by norm_num)
    rw [he,Nat.cast_zero] at h₁
    linarith
  have hu : 1 ≤ (s.degree:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he)
  refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _) hb)
  change mass a+mass b ≤ distance c a b
  linarith [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hu),show 0 ≤ ω*s.slow by positivity]

def origin := P.jet 0 0 0 0

theorem piece_limit {X : Type*} {f : Filter X} {g : X → ℂ} {ord : X → Y} (hy : y ∈ J)
    (ho : Tendsto ord f (𝓝 y)) (hg : Tendsto g f (𝓝 0)) (hc : ∀ᶠ x in f, Escape (g x)⁻¹) :
    Tendsto (fun x => P.piece 0 0 0 (g x,ord x)) f (𝓝 (P.origin y)) := by
  have he : ∀ᶠ x in f, g x ≠ 0 := hc.mono fun x h hz => by norm_num [hz,Escape] at h
  simp only [piece,Nat.factorial_zero,Nat.cast_one,div_one]
  refine tendsto_tsum_of_dominated_convergence (F.B.summable.mul_left ((0:ℕ).factorial*(base ω 0/1)^span ω 0 0)) ?_ ?_
  · intro w
    have h := P.filled_disc 0 0 0 w
    have hu := ((F.amp_hol hy w).continuousAt.tendsto.comp ho).mul
      ((h.hol 0 (by rw [norm_zero]; exact h.pos.le)).continuousAt.tendsto.comp hg)
    simp only [jetWord,Slow.Taylor.term,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    refine hu.congr' ?_
    filter_upwards [he] with x hx
    simp only [Function.comp_apply,filled,Slow.Taylor.fill_eq hx,atom,Nat.factorial_zero,Nat.cast_one,div_one]
    rfl
  filter_upwards [hc,ho.eventually (F.openJ.mem_nhds hy)] with x hx hy w
  exact (P.pole_term (s := (label ω 0 0,0)) hy (P.origin_guard hx w)).2

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

