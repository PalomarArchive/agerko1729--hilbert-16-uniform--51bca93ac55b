module

public import Hilbert16.Interior.LinkActionCases
public import Hilbert16.Interior.LinkOrderedClock
public import Hilbert16.Interior.SectorStable

@[expose] public section

/-! # Choosing the lower pivot from the physical clock data -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r a : ℝ}
open Flags.Layout.Canvas
variable (T : Bridge.Clock C (L ∘ q ∘ C.back))
    {I : Set (Links.Ordinary C (Point Q n))} {δ : Links.Ordinary C (Point Q n) → ℂ}

lemma lower_key (h : Hits C q p b e) (hb : 0 < b) (hl : low C q lower) :
    ∃ W : Key C q lower Transfer.RealForm.scalar,b ≤ W.value := by
  obtain ⟨M,hM⟩ := hl
  have hu := h.mono fun i h => h.2.1
  obtain ⟨W⟩ := Links.key C q lower Transfer.RealForm.scalar
    ((hu.and hM).mono fun _ hi => by rw [Real.norm_eq_abs,abs_of_pos (hb.trans_le hi.1)]; exact hi.2)
  exact ⟨W,ge_of_tendsto (limit_hits C q W.limit) hu⟩

theorem gauge (h : Hits C q p b e) (hb : 0 < b) (ht : Ahead T)
    (hI : I ∈ 𝓝 (center C (Point Q n))) (hδ : AnalyticOnNhd ℂ δ I) (hs : ∀ y∈I,‖δ y‖ < Contour.width) :
    ∃ J ∈ 𝓝 (center C (Point Q n)),J ⊆ I ∧ ∃ D : Pivots C.layout T.r,
      ∃ G : Gauge D (view T J), (D.t=0 → b ≤ D.u) ∧ G.delta = δ ∧
        (∀ u : Env C (Point Q n),G.len (eval C u.1 u.2) = ↑(L (arg C q u)) ∧
          G.q (eval C u.1 u.2) = ↑(lower (arg C q u))) := by
  have hd := T.support _ T.pos.ne'
  have hl := Logged.support (v:=L ∘ q) T ht.1
  have hL (u : Env C (Point Q n)) : action T L (eval C u.1 u.2) = ↑(L (arg C q u)) := by
    rw [action_eq,arg,map_add]; rfl
  rcases ht.2.2 with hq|⟨S,hS,_⟩
  · obtain ⟨W,hW⟩ := lower_key h hb hq
    let c := center C (Point Q n)
    have hv : ‖W.map c-(W.value:ℂ)‖ < W.value/2000 := by
      rw [show W.map c=(W.value:ℂ) from W.starts,sub_self,norm_zero]
      linarith
    let J := {y | y∈I ∧ AnalyticAt ℂ W.map y ∧ ‖W.map y-(W.value:ℂ)‖ < W.value/2000}
    have hj : J∈𝓝 c := Filter.Eventually.and hI (W.hol.eventually_analyticAt.and
      ((W.hol.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const hv))
    have h₀ : 0 < T.r := (Fin.zero_le _).trans_lt (C.layout.child_lt hd)
    let D : Pivots C.layout T.r := ⟨hd,0,h₀,fun he => (he rfl).elim,
      by rw [Pivots.zero_coeff,sub_zero]; exact hl,W.value,hb.trans_le hW,T.a T.r,T.pos⟩
    let R : (view T J).Clock := ⟨0,W.map,fun _ h => h.2.1,fun _ _ he => (he rfl).elim⟩
    let G : Gauge D (view T J) := ⟨principal T L J,R,δ,fun _ h => hδ _ h.1,fun _ h => hs _ h.1,fun _ _ h => h.2.2⟩
    refine ⟨J,hj,fun _ h => h.1,D,G,fun _ => hW,rfl,fun u => ⟨hL u,?_⟩⟩
    unfold Flags.Layout.Canvas.Gauge.q; rw [ite_eq_left (show D.t=0 from rfl)]
    exact W.same u
  have hu := Logged.support (v:=lower ∘ q) S ht.2.1
  have he := S.support _ S.pos.ne'
  have hn : S.r ≠ 0 := ((Fin.zero_le _).trans_lt (C.layout.child_lt he)).ne'
  have hv : logged C.layout (C.layout.coeff T.r-C.layout.coeff S.r) := by
    intro i hi
    by_cases hz : C.layout.coeff S.r i=0
    · exact hl i (by simpa [hz] using hi)
    exact hu i hz
  let D : Pivots C.layout T.r := ⟨hd,S.r,hS,fun _ => he,hv,S.a S.r,S.pos,T.a T.r,T.pos⟩
  let G : Gauge D (view T I) := ⟨principal T L I,alternate T S lower I,δ,hδ,hs,fun h => (hn h).elim⟩
  refine ⟨I,hI,Subset.rfl,D,G,fun h => (hn h).elim,rfl,fun u => ⟨hL u,?_⟩⟩
  unfold Flags.Layout.Canvas.Gauge.q; rw [ite_eq_right (show D.t≠0 from hn)]
  change action S lower (eval C u.1 u.2) = _
  rw [action_eq,arg,map_add]; rfl

end Hilbert16.Interior.Links.Action
