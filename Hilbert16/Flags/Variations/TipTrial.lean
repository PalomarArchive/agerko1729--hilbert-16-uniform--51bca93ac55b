module

public import Hilbert16.Flags.Variations.TipArc
public import Hilbert16.Flags.Variations.TipGradient
public import Hilbert16.Flags.Variations.Prepared

@[expose] public section

/-! The slope of a simple terminal equation has a common
ordinary limit in both sectors. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

theorem tip_slope (T : GraphTangent n ι) (hc : D.Clean) (x : X) :
    T.sense L bg 0 (D.centralBranch 0).root x = T.partialTip D x.2 := by
  have he : (fun t => (D.centralBranch 0).root (x.1,t)) = D.centerValue :=
    funext fun _ => zero_branch_eq hc _
  simp only [GraphTangent.sense,he,partialTip]

variable {κ : Type} {m : Filter (κ × ℂ)} {z : κ → Point n (ι → ℂ)}
    (h : P.OrdinaryReady y)
    (ht : Tendsto (fun a : κ × ℂ => (z a.1).2 + a.2 • v) m (𝓝 y))
    (hc : D.Clean) (hd : AnalyticAt ℂ D.centerValue y)
local notation "γ" => fun r => tipArc P L bg v (z r)
local notation "T" => motion L bg P v
local notation "B" => Tree.root (D.centralBranch 0)

include h ht hc hd in
theorem OrdinaryReady.tip_slope :
    Tendsto ((T).sense L bg 0 (B) ∘ uncurry (γ)) m (𝓝 ((T).partialTip D y)) := by
  have hs : AnalyticAt ℂ ((T).partialTip D) y :=
    ((hd.fderiv.contDiffAt (n:=⊤)).clm_apply (h.tip_analytic v).contDiffAt).analyticAt
  exact (hs.continuousAt.tendsto.comp (h.arc_base ht)).congr' (.of_forall fun _ => (Profile.tip_slope _ hc _).symm)

include h ht hc hd in
theorem OrdinaryReady.tip_gradient :
    Tendsto (fun a => fderiv ℝ ((B) ∘ P.tipArc L bg v (z a.1)) a.2) m
      (𝓝 (DiscEstimate.gradient ((T).partialTip D y))) := by
  have he : (D.centralBranch 0).Legal {y} := by
    have hk := hc.branch (k:=0) (Nat.zero_le _)
    have ha := D.centralBranch_value (k:=0) (Nat.zero_le _)
    generalize D.centralBranch 0 = V at hk ha ⊢
    cases V with
    | pair F =>
      change F false = F true at hk
      change F true = D.centerValue at ha
      rintro (_|_) _ rfl
      · rw [hk,ha]; exact hd
      · rw [ha]; exact hd
  exact TipFollowing.gradient (fun d _ => h.tip ht d) (mem_singleton _) he (h.tip_slope ht hc hd)

variable {a : ι → ℝ} {J : Set (ι → ℂ)} {C : L.Register bg a}
    {p : Junction n (ι → ℂ)} {z' : p.ι → Point n (ι → ℂ)} {m' : Filter (p.ι × ℂ)}

theorem OrdinaryReady.tip_trial (h : P.OrdinaryReady (Complexify.lift a))
    (hu : Tendsto (fun x : p.ι × ℂ => (z' x.1).2+x.2 • v) m' (𝓝 (Complexify.lift a)))
    (hv : P.valid L bg C J) (hy : Complexify.lift a ∈ J) (hl : Tendsto Prod.fst m' p.l) :
    C.panel.DiscTrial J 0 ((P.motion L bg v).sense L bg) p m' (fun r => P.tipArc L bg v (z' r)) :=
  GraphTangent.tip_trial (fun d _ => h.tip hu d) (hv.2 v).1 hy hl

end Hilbert16.Flags.Layout.Profile


