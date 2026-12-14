module

public import Hilbert16.Defects.Along

@[expose] public section

/-! Realization of the two weight forms on forward flag paths. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M K A B C U ε J T X W : ℝ} {N : ℕ}

def cutoffWeight (r : Fin (n+1)) (k : Option (Fin (n+1))) (z : ℂ) :=
  Real.exp (L.path a b r z).re * Site.secondary (fun m => L.path a b m z) k

def junctionWeight (j : Fin (n+1)) (u : ℝ) := Real.exp (L.realPath a b j u) / L.rate a b j u

/-- The support and the formulas of the weights. A cutoff is taken
on a buffered band, including the side. When this band lies inside
the current one, its junction keeps an inverse-rate margin. -/
inductive DefectForm (A U ε J : ℝ) (i j : Fin (n+1)) (z : ℂ) : ℝ → ℝ → Prop where
  | junction (inner : i ≤ j) (collar : L.rate a b j z.re * L.cosine a b j z ≤ J) :
      DefectForm A U ε J i j z (L.realPath a b j z.re) (L.junctionWeight a b j z.re)
  | cutoff (r : Fin (n+1)) (k : Option (Fin (n+1))) (dep : L.dep r)
      (order : j < r) (lead : L.child r ≤ j) (secondary : ∀ m ∈ k, m ≤ j)
      (buffer : ∃ p ∈ Icc 2 U, 0 ≤ (L.sideFn a b j A p z).re)
      (margin : i ≤ j → ε ≤ L.rate a b j z.re * L.cosine a b j z) :
      DefectForm A U ε J i j z (L.path a b r z).re (L.cutoffWeight a b r k z)

/-- K accommodates the request and its derivative and side parameters. -/
structure Request (M C U ε J K : ℝ) (N : ℕ) : Prop where
  fixed : M ≤ K
  height : 2*C ≤ K
  upper : 2 ≤ U
  polynomial : U+1 < (N : ℝ)
  order : 2 ≤ N
  large : 8 ≤ K
  collar : 8*(1+J) ≤ K
  margin : 8 ≤ K*ε

lemma exists_request (M C U ε J : ℝ) (hU : 2 ≤ U) (he : 0 < ε) :
    ∃ K N, Request M C U ε J K N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  obtain ⟨K,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop (2*C)).and
    ((eventually_ge_atTop 8).and ((eventually_ge_atTop (8*(1+J))).and (eventually_ge_atTop (8/ε)))))).exists
  exact ⟨K,N,h₁,h₂,hU,hN,by exact_mod_cast (show (2:ℝ) ≤ N by linarith),h₃,h₄,(div_le_iff₀ he).mp h₅⟩

variable {L a b} {z : ℂ}

namespace Along

variable (D : L.Along a b M A B C U ε N i T)
  (P : Request M C U ε J K N) (hj : prev i ≤ j) (hz : L.FirstSector a b B C j z)
  (h : L.DefectForm a b A U ε J i j z X W)

include D P hj hz h in
lemma polynomial : 1 ≤ 2 * L.cosine a b (prev i) z * L.realPath a b (prev i) z.re ^ N := by
  cases h with
  | junction hi _ =>
    exact D.current hj hz ⟨le_rfl,P.upper⟩ (fun he => (((prev_lt D.track.nz).trans_le hi).ne' he).elim)
  | cutoff _ _ _ _ _ _ hb _ =>
    obtain ⟨p,hp,hs⟩ := hb
    exact D.current hj hz hp (fun _ => hs)

include D P hj hz h in
lemma angle_pos : 0 < L.cosine a b (prev i) z :=
  pos_of_mul_pos_right (pos_of_mul_pos_left (zero_lt_one.trans_le (D.polynomial P hj hz h))
    (pow_nonneg ((D.track.log _).pos hz.1).le _)) two_pos.le

/-- The comparison uses the real part of the whole scale. It therefore
also applies to the uncorrected side and the growth factors of §5.19. -/
def site : Site D.track j K where
  current := hj
  const := P.fixed
  u := z.re
  hu := hz.1
  t := z.im
  width := by
    have hh := (D.track.value (prev i) _ hz.1).lower
    have hw := (D.nest hj hz).2.1
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg z.im),hw,P.height]
  z m := L.path a b m z
  phases k hk := (D.strip k z (D.nest hk hz)).phases
  sector := hz.2.2
  angle := D.angle_pos P hj hz h
  x := L.reScale a b (prev i) z
  nonneg := (mul_nonneg (half_pos (Real.exp_pos _)).le (D.angle_pos P hj hz h).le).trans
    (D.strip _ z (D.nest hj hz)).amplitude.1
  upper := (D.strip _ z (D.nest hj hz)).amplitude.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right D.track.fixed (Real.exp_pos _).le) (D.angle_pos P hj hz h).le)

lemma site_buffer (he : i ≤ j → ε ≤ L.rate a b j z.re * L.cosine a b j z) :
    (D.site P hj hz h).Buffer N := by
  let Q := D.site P hj hz h
  refine ⟨P.order,(D.polynomial P hj hz h).trans ?_,?_,P.large⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [P.large]) Q.angle.le) (pow_nonneg (Q.X_pos _).le _)
  intro k hk hk'
  have h₁ : ε ≤ Q.D k * Q.η k := by
    rcases hk'.eq_or_lt with rfl | hlt
    · exact he hk
    exact (le_max_right _ _).trans ((D.strip j z hz).nest k hlt)
  exact P.margin.trans (by rw [mul_assoc,mul_comm (Q.η k)]; gcongr; linarith [P.large])

lemma dominant (hr : L.dep r) (ho : j < r) (hl : L.child r ≤ j)
    {p : ℝ} (hp : p ∈ Icc 2 U) (hs : 0 ≤ (L.sideFn a b j A p z).re) :
    (D.site P hj hz h).Dominant r (L.child r) := by
  have hs' : 0 ≤ (L.sideFn a b (L.child r) A p z).re := by
    rcases hl.eq_or_lt with he | h'
    · rwa [he]
    have hh := D.smaller h' hz hp
    exact (half_pos hh.1).le.trans hh.2
  have hd := D.strip _ z (D.nest hl hz)
  exact ⟨ho,hl,fun v hv => (D.dep r hr v hv).1,(D.dep r hr _ hz.1).2,
    hd.leading r hr rfl p hp hs',hd.taylor r hr rfl⟩

lemma valid : ∃ H : Weight (D.site P hj hz h).point N, H.Valid M ∧ H.R = X ∧ H.U = W := by
  let Q := D.site P hj hz h
  cases h with
  | junction hi hc =>
    have h₁ : 8 * (1 + Q.D j * Q.η j) ≤ K := by
      change 8 * (1 + L.rate a b j z.re * L.cosine a b j z) ≤ K
      linarith [P.collar]
    exact Q.junction P.order hi h₁
  | cutoff r k hr ho hl hk hp he =>
    obtain ⟨p,hp,hs⟩ := hp
    exact Q.cutoff (D.site_buffer P hj hz _ he) (D.dominant P hj hz _ hr ho hl hp hs) k hk

end Along
end Hilbert16.Flags.Layout

