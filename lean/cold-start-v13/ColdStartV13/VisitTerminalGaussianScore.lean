import ColdStartV13.VisitTerminalSpatialMotion
import ColdStartV13.VisitComplementDensity
namespace ColdStartV13.VisitTerminalGaussianScore
open Real MeasureTheory InnerProductSpace
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift
noncomputable section
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ
abbrev Base (S C E : Type*) [NormedAddCommGroup C] [InnerProductSpace ℝ C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] := S×(C→L[ℝ]E)
def old : Tape S C E→L[ℝ]Base S C E := (ContinuousLinearMap.fst ℝ _ _).prod
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def extra : Tape S C E→L[ℝ]E := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def den [FiniteDimensional ℝ E] (p : Base S C E→ℝ) (x:Tape S C E) := p (old x)*stdDensity (extra x)
def source (p : Base S C E→ℝ) (x:Tape S C E) (q:E) : C→L[ℝ]ℝ :=
  (fderiv ℝ (Real.log ∘ p) (old x)).comp ((0:C→L[ℝ]S).prod (rankOne ℝ q)) + (innerSL ℝ q).comp x.2.1
variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem log_normal (A w : E) : fderiv ℝ (fun y:E=>Real.log (stdDensity y)) A w= -ip A w := by
  let b : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hb : 0 < b := by dsimp [b]; positivity
  have e : (fun y:E=>Real.log (stdDensity y))=fun y=>Real.log b + (-‖y‖^2/2) := by
    funext y; change Real.log (b*Real.exp _) = _
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hQ : HasFDerivAt (fun y:E=> -‖y‖^2/2) (-(innerSL ℝ A)) A := by
    convert ((hasStrictFDerivAt_norm_sq A).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext y; ring
    · ext y; simp [innerSL_apply_apply]
  rw [e,(hQ.const_add _).fderiv]; rfl
variable [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem positive (p : Base S C E→ℝ) (hp : ∀z,0<p z) (x:Tape S C E) : 0<den p x :=
  mul_pos (hp _) (stdDensity_pos _)
omit [MeasurableSpace E] [BorelSpace E] in
theorem diff (p : Base S C E→ℝ) (hp : Differentiable ℝ p) : Differentiable ℝ (den p) :=
  (hp.comp old.differentiable).mul ((stdDensity_contDiff.differentiable (by norm_num)).comp extra.differentiable)
omit [MeasurableSpace E] [BorelSpace E] in
/-- Directional Gaussian correction for the augmented tape. The independent fresh normal
score cancels exactly with its own Gaussian reference, with no assumption on the lower
observation's score or on how the old array rows are correlated. -/
theorem cancel (p : Base S C E→ℝ) (hp : Differentiable ℝ p) (hpos : ∀z,0<p z)
    (x:Tape S C E) (a:C×ℝ) (q:E) :
    fderiv ℝ (Real.log ∘ den p) x (dir a q)+ip q (line a x)=source p x q a.1 := by
  let f := Real.log ∘ p
  let g := fun y:E=>Real.log (stdDensity y)
  have he : Real.log ∘ den p = (f ∘ old)+(g ∘ extra) := by
    funext z; exact Real.log_mul (hpos _).ne' (stdDensity_pos _).ne'
  have hg := (((stdDensity_contDiff.log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num) (extra x)).hasFDerivAt.comp x (extra (S:=S) (C:=C) (E:=E)).hasFDerivAt)
  have h1 : HasFDerivAt (f ∘ old) ((fderiv ℝ f (old x)).comp old) x :=
    (((hp.log (fun z=>(hpos z).ne')) (old x)).hasFDerivAt).comp x (old (S:=S) (C:=C) (E:=E)).hasFDerivAt
  have h2 : HasFDerivAt (g ∘ extra) ((fderiv ℝ g (extra x)).comp extra) x := hg
  rw [he,(h1.add h2).fderiv]
  change (fderiv ℝ f (old x) (0,(innerSL ℝ a.1).smulRight q)+fderiv ℝ g (extra x) (a.2 • q)) +
    ip q (x.2.1 a.1 + a.2 • extra x)=fderiv ℝ f (old x) (0,(innerSL ℝ a.1).smulRight q) + ip q (x.2.1 a.1)
  rw [show g=(fun y:E=>Real.log (stdDensity y)) from rfl,log_normal,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm (extra x) q]
  ring
omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual input score on the position-preserving spare direction l and its error on
e−l give both the physical tested momentum and the h-velocity marks on the same tape. -/
theorem marks (p0 : Base S C E→ℝ) (hp : Differentiable ℝ p0) (hpos : ∀z,0<p0 z)
    (l e : C) (χ p h : ℝ) (x:Tape S C E) (q:E) :
    let r := path l e χ p h
    let v := speed l e χ p h
    let z := source p0 x q l
    let f := source p0 x q (e-l)
    (fderiv ℝ (Real.log ∘ den p0) x (dir r q)+ip q (line r x))=gain p*(z+(1+h)*f) ∧
    (fderiv ℝ (Real.log ∘ den p0) x (dir v q)+ip q (line v x))=gain p*f := by
  intro r v z f
  rw [cancel p0 hp hpos,cancel p0 hp hpos]
  simp only [r,v,path,speed,z,f,map_add,map_sub,map_smul,smul_eq_mul]
  exact ⟨by ring,trivial⟩
end
end ColdStartV13.VisitTerminalGaussianScore
#print axioms ColdStartV13.VisitTerminalGaussianScore.marks
