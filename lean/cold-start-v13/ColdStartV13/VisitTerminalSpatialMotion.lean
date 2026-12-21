import ColdStartV13.VisitTerminalReadGeometry
import ColdStartV13.VisitTerminalTestedScore
namespace ColdStartV13.VisitTerminalSpatialMotion
open MeasureTheory Real
open ColdStartV13.VisitTerminalReadGeometry
noncomputable section
variable {C E S : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]
abbrev Tape (S C E : Type*) [NormedAddCommGroup C] [InnerProductSpace ℝ C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  S×((C→L[ℝ]E)×E)
def line (r : C×ℝ) : Tape S C E→L[ℝ]E :=
  ((ContinuousLinearMap.apply ℝ E r.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
  r.2 • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def read (n : C) (r : C×ℝ) : Tape S C E→L[ℝ](S×(E×E)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((line (n,(0:ℝ))).prod (line r))
def dir (a : C×ℝ) (v : E) : Tape S C E := (0,((innerSL ℝ a.1).smulRight v,a.2 • v))
theorem line_apply (r:C×ℝ) (x:Tape S C E) : line r x=x.2.1 r.1+r.2 • x.2.2 := rfl
theorem line_dir (a r:C×ℝ) (v:E) : line r (dir a v : Tape S C E) = ip2 a r • v := by
  change inner ℝ a.1 r.1 • v+r.2 • (a.2 • v)=(inner ℝ a.1 r.1+a.2*r.2) • v
  rw [smul_smul,mul_comm,add_smul]
theorem dot (l e : C) {χ p h : ℝ} (hN : 0<1/p-χ*h^2) (x:Tape S C E) :
    HasDerivAt (fun u=>line (path l e χ p u) x) (line (speed l e χ p h) x) h := by
  let K : (C×ℝ)→L[ℝ]E := x.2.1.comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.snd ℝ C ℝ).smulRight x.2.2
  exact K.hasFDerivAt.comp_hasDerivAt h (deriv_path l e hN)
theorem normal (n : C) (r v:C×ℝ) (q:E) (hR : ip2 r r=1) (hNR : ip2 r (n,0)=0)
    (hNV : ip2 v (n,0)=0) (hRV : ip2 v r=0) :
    read n r (dir r q : Tape S C E)=(0,(0,q)) ∧
    read n r (dir v q : Tape S C E)=0 := by
  change (0, (line (n,0) (dir r q : Tape S C E),line r (dir r q : Tape S C E)))=_ ∧
    (0, (line (n,0) (dir v q : Tape S C E),line r (dir v q : Tape S C E)))=_
  simp only [line_dir,hR,hNR,hNV,hRV,zero_smul,one_smul]; exact ⟨trivial,rfl⟩
/-- Actual h derivative and normal/tangent directions for an arbitrary spatial dimension,
including every padded fixed mark. The last direction contributes zero to every observed row. -/
theorem actual (l e n : C) {χ h p : ℝ} (hl : inner ℝ l l=1+χ) (he : inner ℝ e e=1)
    (hle : inner ℝ l e=1) (hn : inner ℝ l n=0) (hen : inner ℝ e n=0) (hnn : inner ℝ n n=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10) (hp : 10≤p) (hW : h*(p+2)≤3/2)
    (x:Tape S C E) (q:E) :
    let r := path l e χ p h
    let v := speed l e χ p h
    HasDerivAt (fun u=>line (path l e χ p u) x) (line v x) h ∧
    read n r (dir r q : Tape S C E)=(0,(0,q)) ∧ read n r (dir v q : Tape S C E)=0 := by
  obtain ⟨hR,_,hrn,hvn,hvr⟩ := orthonormal l e n hl he hle hn hen hnn hχ hχ₁ hh hh' hp hW
  exact ⟨dot l e (VisitTerminalJointFactor.usable hχ hχ₁ hh hh' hp hW) x,normal n _ _ q hR hrn hvn hvr⟩
end
end ColdStartV13.VisitTerminalSpatialMotion
#print axioms ColdStartV13.VisitTerminalSpatialMotion.actual
