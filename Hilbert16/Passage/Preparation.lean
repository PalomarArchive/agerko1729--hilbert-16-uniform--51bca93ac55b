module

public import Hilbert16.Passage.Tube

@[expose] public section

/-! Passage from eventual ordinary growth and smooth gluing to the
weighted setting on a fixed tail of the ray. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Filter Set Topology Maximum

namespace Band

variable (P : Band) (c : ℝ) (hc : P.b ≤ c)

lemma narrowed (hc : P.b ≤ c) : widened c P.v P.m P.δ ⊆ P.W :=
  fun _ hz => ⟨hc.trans hz.1,hz.2⟩

/-- Move the left endpoint keeping both corrections and their domains. -/
def cut : Band :=
  { P with
    b := c
    buffer := fun _ hz => P.buffer ⟨hc.trans hz.1,hz.2⟩
    radius := fun u hu => P.radius _ (hc.trans hu)
    margin := fun u hu => P.margin _ (hc.trans hu)
    zero := fun u hu => P.zero _ (hc.trans hu)
    slope := fun u hu => P.slope _ (hc.trans hu)
    below := fun u hu => P.below _ (hc.trans hu)
    above := fun u hu => P.above _ (hc.trans hu)
    escape := by
      intro t
      obtain ⟨R,hR⟩ := P.escape t
      exact ⟨R,fun z hz => hR z (P.narrowed c hc hz)⟩
    angle := fun z hz => P.angle z (P.narrowed c hc hz)
    upper := fun z hz => P.upper z (P.narrowed c hc hz)
    lowerZ := fun z hz => P.lowerZ z (P.narrowed c hc hz)
    upperL := fun z hz => P.upperL z (P.narrowed c hc hz) }

end Band
end Hilbert16.CauchyGreen

namespace Hilbert16.Flags.Layout

open Filter Set Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {P : CauchyGreen.Band}

lemma DefectList.mono (h : L.DefectList a b A B C U ε J i O S) (hs : Ω ⊆ O) :
    L.DefectList a b A B C U ε J i Ω S :=
  fun t ht => (h t ht).filter_mono (inf_le_inf_right _ (inf_le_inf_left _ (principal_mono.mpr hs)))

/-- The analytic inputs for one application of the weighted principle.
A common real-part bound suffices for both the interior and frontier. -/
structure GlueBounds (P : CauchyGreen.Band) (G : Expansion.Level) (S : Terms ℂ) : Prop where
  smooth : ∀ᶠ z in far P.W, ContDiffAt ℝ 1 G.G z
  control : Control (far P.W) S (CauchyGreen.dbar G.G)
  growth : ∃ C ≥ 0, ∃ h, ∀ᶠ z in far P.W, ‖G.G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + h)
  ray : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ G.scale u

/-- Build a passage from the flag and gluing estimates. All conditions
on defects and growth may hold only eventually. -/
theorem Along.passage (D : L.Along a b M A B C U ε N i T) (Q : Request M C U ε J K N)
    (hp : p ∈ Icc 2 U) (hP : P.f = L.path a b (prev i))
    (hL : P.L = L.sideFn a b (prev i) A p)
    (hs : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z)
    (hd : L.DefectList a b A B C U ε J i P.W S) (hg : GlueBounds P G S) :
    ∃ H : L.Passage a b i G, H.M = M ∧ H.K = K ∧ H.B = B ∧ H.C = C ∧ H.P.O = P.O := by
  obtain ⟨r,hr,e,he⟩ := hd.defects D Q hg.control
  obtain ⟨c,hc,X,hX⟩ := hg.growth
  obtain ⟨d,hd'⟩ := eventually_far.mp hX
  obtain ⟨d',hd''⟩ := eventually_far.mp hg.smooth
  let u := max P.b (max e (max d (d'+1)))
  have hu : P.b ≤ u := le_max_left _ _
  have hu' : max e (max d (d'+1)) ≤ u := le_max_right _ _
  obtain ⟨hu₁,hu₂,hu₃⟩ := (max_le_iff.mp hu').imp_right max_le_iff.mp
  let P' := P.cut u hu
  have hh : P'.W ⊆ P.W := P.narrowed u hu
  obtain ⟨E,hE,_,_,hdom⟩ := he P'.W hh (fun _ hz => hu₁.trans hz.1)
  have hB (z : ℂ) (hz : z ∈ P'.W) := hd' z (hh hz) (hu₂.trans hz.1)
  let H : P'.Bounds G.G := {
    smooth := by
      intro z hz
      have ht : u ≤ z.re := hz.1
      exact (hd'' z (hh hz) (by linarith)).contDiffWithinAt
    C := c
    C_nonneg := hc
    Bg := X
    Bfront := X
    growth := by
      intro z hz
      apply (hB z hz).trans
      have ht := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (P.f z)))
      rw [Complex.norm_exp] at ht
      exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left ht hc) _)
    boundary := fun z hz _ => hB z hz
    E := E
    dominates := by change E.Dominates P.L; rw [hL]; exact hdom p hp }
  refine ⟨⟨M,K,A,B,C,U,ε,J,N,T,D,Q,p,hp,P',hP,hL,H,fun z hz => hs z (hh hz),hg.ray,
    S,hd.mono hh,r,hr,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact hE

end Hilbert16.Flags.Layout

