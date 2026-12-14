module

public import Hilbert16.Flags.Spans.Traversal
public import Hilbert16.Flags.PartDiscs
public import Hilbert16.Flags.Intrinsic.DeckRows

@[expose] public section

/-! A positive surplus on transitions remains positive at
the raw points of two successive restored levels. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k a : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q ≤ n+1}
  {c : ℂ} {U : Tree n Y q}

lemma EdgeDecay.branch (h : T.EdgeDecay W X k U b) (ha : a ≤ q) :
    T.EdgeDecay W X k (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {base : β × ℂ → Point n (ι→ℂ)} {V : Tree n (ι→ℂ) (n+1)}
local notation "X" => D.route bg ε base

def Jumps (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (V : Tree n (ι→ℂ) (n+1)) :=
  ∀ i : Fin n,∃ e>0,∀ᶠ δ in 𝓝[>] (0:ℝ),Implicit.Rate (D.overlap bg C i.succ A r δ)
    (Complex.re ∘ coord i.succ ∘ D.raw bg i.succ) e
    ((V.centralBranch (i.val+2)).root ∘ D.raw bg i.succ - (V.centralBranch (i.val+1)).root ∘ D.raw bg i.castSucc)

lemma overlap_bind (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (i : Fin (n+1))
    (η : ℝ) (he : 0 < η) : (𝓝[>] (0:ℝ)).bind (D.overlap bg C i A r) ≤ D.overlap bg C i A r η := by
  intro S hS
  refine eventually_bind.mpr ((TestPath.small_parameters he).mono fun δ hδ => ?_)
  exact (inf_le_inf ((D.sample bg C).part_mono hδ.2) ((D.sample bg C).part_mono hδ.2)) hS

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hR hr hq hd hs

theorem Bounds.jumps {F : Panels n (ι→ℂ)} (hv : F.Fits J V) (hc : V.Clean)
    (hp : T.SidePhase (D.phase bg ε)) (he : T.EdgeDecay (D.phase bg ε) X t V le_rfl) :
    D.Jumps bg C A r V := by
  intro i
  let j := i.succ
  let s := (𝓝[>] (0:ℝ)).bind (D.overlap bg C j A r)
  let W := V.centralBranch (j.val+1)
  have hj : j ≠ 0 := Fin.succ_ne_zero _
  have hl : s ≤ T.flank j t := G.flank_of_overlap h H hC hr hq hd hs hj (D.overlap_bind bg C A r j)
  have hl' := hl.trans (T.flank_later _ (Nat.zero_le _))
  obtain ⟨_,h₁,h₂,h₃⟩ := G.actual_pair (i:=j) h hR H base (.inr rfl)
  rw [previous,ite_eq_right hj,show prev j = i.castSucc by apply Fin.ext;rfl] at h₂
  have hg : Expansion.Decays (T.flank j t) (fun x => (D.phase bg ε j x).re)
      (Tree.crossingError (X (j.val+1)) (X j.val) (D.phase bg ε j) W 0) := (he.branch j.isLt).1
  have hj' : W.Legal J := (Tree.branch_fits hv j.isLt).legal
  have hz : W.Clean := hc.branch j.isLt
  rw [Moving.cut_at_origin hj' hz.1 j,show W.next 0=V.centralBranch j.val from Tree.centralBranch_next _ j.isLt] at hg
  obtain ⟨e,he,hg⟩ := hg
  have ha := hp.large j t
  have hh : ∀ᶠ x in s,0 ≤ (coord j (D.raw bg j x)).re ∧
      ‖W.root (D.raw bg j x)-(V.centralBranch j.val).root (D.raw bg i.castSucc x)‖ ≤
      Real.exp (-(e/2)*(coord j (D.raw bg j x)).re) := by
    filter_upwards [(hg.absorb ha (half_lt_self he)).filter_mono hl,
      (ha.eventually_ge_atTop 0).filter_mono hl,h₁.filter_mono hl',h₂.filter_mono hl',h₃.filter_mono hl']
      with x hx ha hb hc hd
    simp only [Pi.sub_apply,comp_apply,hb,hc,hd] at hx ha
    exact ⟨ha,hx⟩
  refine ⟨e/2,half_pos he,(eventually_bind.mp hh).mono fun δ hh c hce => ?_⟩
  exact hh.mono fun x hx => hx.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hce.le) hx.1))

end Hilbert16.Flags.Layout.Deck
