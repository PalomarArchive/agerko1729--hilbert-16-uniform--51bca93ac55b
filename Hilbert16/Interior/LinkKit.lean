module

public import Hilbert16.Interior.LinkOrdinary

@[expose] public section

/-! # Fitting complex transfers to angularly unrestricted real argument boxes -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q}

theorem small_box {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) {d : ℝ} (hd : 0 < d) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ Bridge.Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧
      K ⊆ closedBall p d ∧ 0 < ρ ∧ ρ ≤ d ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  have he : ∀ᶠ w : KernelArg Q n in 𝓝 (p,0,0), w.1 ∈ closedBall p d ∧ w.2.2 ≤ d :=
    ((continuousAt_fst (p := ((p,0,0) : KernelArg Q n))).tendsto.eventually (closedBall_mem_nhds p hd)).and
      ((continuousAt_snd.snd.tendsto.eventually_lt_const hd).mono fun _ h => h.le)
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,hh⟩ := Bridge.near_box (h.and he)
  have hv (v : Q) (hv : v ∈ K) := (hh (v,0,ρ) ⟨hv,mem_closedBall_self hρ.le,neg_le_self hρ.le,le_rfl⟩).2
  exact ⟨O,K,ρ,ho,hm,hs,hk,fun _ hv' => (hv _ hv').1,hρ,(hv _ (hs ho)).2,fun w hw => (hh w hw).1⟩

namespace Normal

variable (A : Germ B p) {O : Domain Q} {K : Set Q} {ρ : ℝ}

structure Fits (G : B.Kit O K ρ ρ) : Prop where
  compact : IsCompact K
  sub : K ⊆ closedBall p A.d
  small : ρ ≤ A.d

theorem fit (h : AnalyticAt ℝ B.f (p,0,0)) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧ Fits A G := by
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hp,hr,hd,hf⟩ := small_box h.eventually_analyticAt A.positive
  obtain ⟨G⟩ := B.kit O hk hs hr hr hf
  exact ⟨O,K,ρ,G,ho,hm,hk,hp,hd⟩

variable {A} {G : B.Kit O K ρ ρ} (h : Fits A G)
  {x : Model.Point Q n} {b : Bool}

include h in
theorem Fits.key (hx : x ∈ (G.domain b).U) : dist (Normal.key x) (Anchor p) ≤ A.d := by
  obtain ⟨hx,h₃,_⟩ := (G.mem_domain _ _).mp hx
  obtain ⟨hv,ha,_,_,_,h₁,h₂,hz⟩ := Model.domain_sub O G.subset G.pos hx
  have hd := G.small.trans h.small
  refine small_param.mpr ⟨?_,?_,hz.trans hd⟩
  · simpa [Normal.key,Prod.dist_eq] using And.intro (mem_closedBall.mp (h.sub hv)) (And.intro (h₁.trans hd) (h₃.le.trans hd))
  refine (pi_norm_le_iff_of_nonneg A.positive.le).mpr (Fin.cases ?_ (fun i => ?_))
  · exact h₂.trans hd
  exact (norm_le_pi_norm x.1.2.1 i).trans (ha.trans hd)

include h in
theorem Fits.endpoint (hx : x ∈ (G.domain true).U) (hL : A.T.threshold < Model.slots 0 x) :
    let s := (A.T.endpoint (Model.slots 0 x) (Normal.key x)).re
    |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (Normal.key x) = s ∧
      Interior.endpoint (B.model true).field x = decode B A.H (Normal.key x,s) := by
  have he := Model.domain_sub O G.subset G.pos hx.1.1
  exact A.endpoint hL (h.key hx) (solves (G.solves _ he)) (fun t ht => (G.room true _ he _ ht).le.trans h.small)

end Normal
end Hilbert16.Interior.Links
