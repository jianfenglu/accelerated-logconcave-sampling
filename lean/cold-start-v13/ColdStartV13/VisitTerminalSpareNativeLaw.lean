import ColdStartV13.VisitTerminalSpareRotation
import ColdStartV13.GaussianObservationTwo
namespace ColdStartV13.VisitTerminalSpareNativeLaw
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpareRotation ColdStartV13.GaussianObservationTwo
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def join (u v : ℝ) (P : E×E) := (u • P.1+v • P.2, v • P.1-u • P.2)
def spareRead (p b : ℝ) (S G : E) := r p b • S + (b*t p) • G
theorem invol (u v : ℝ) (H : u^2+v^2=1) (P : E×E) : join u v (join u v P)=P := by
  apply Prod.ext
  · change u • (u • P.1+v • P.2)+v • (v • P.1-u • P.2)=P.1
    calc
      _=(u^2+v^2) • P.1 := by module
      _=_ := by rw [H,one_smul]
  · change v • (u • P.1+v • P.2)-u • (v • P.1-u • P.2)=P.2
    calc
      _=(u^2+v^2) • P.2 := by module
      _=_ := by rw [H,one_smul]
theorem build {b p : ℝ} (hp : b^2<p) (S G₀ G : E) :
    let U := u p b/r p b
    let V := v p b/r p b
    let Q := rotate (t p/r p b) (-(eig p (b^2)/r p b)) (G₀,G)
    (upperSpare p b S G₀ G,upperLast p b S G₀ G)=join U V (spareRead p b S Q.1,Q.2) := by
  intro U V Q
  obtain ⟨⟨_,hr,_,_⟩,hUV,_,_,_,_⟩ := numeric hp
  have hu : U^2+V^2=1 := by dsimp [U,V]; field_simp; nlinarith only [hUV]
  obtain ⟨ha,hb⟩ := exact_rotation hp S G₀ G
  let P := (upperSpare p b S G₀ G,upperLast p b S G₀ G)
  have h : join U V P=(spareRead p b S Q.1,Q.2) := by
    apply Prod.ext
    · change U • P.1+V • P.2=r p b • S+(b*t p) • ((t p/r p b) • G₀ - (-(eig p (b^2)/r p b)) • G)
      simpa only [U,V,P,neg_smul,sub_neg_eq_add] using ha
    · change V • P.1-U • P.2= (-(eig p (b^2)/r p b)) • G₀+(t p/r p b) • G
      have hh := congrArg Neg.neg hb
      simpa only [P,U,V,neg_div,neg_smul,neg_add_rev,neg_sub,neg_neg,sub_eq_add_neg,add_comm] using hh
  rw [←h,invol _ _ hu]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E
variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
/-- Original spare/noise law is exactly native one-spare attenuation with an independent
unused standard complement. The signal and retained side may have arbitrary joint law. -/
theorem law (μ : Measure A) [SFinite μ] (Y : A→S) (X : A→E) (hY : Measurable Y)
    (hX : Measurable X) {p b : ℝ} (hp : b^2<p) :
    (μ.prod ((stdGaussian E).prod γ)).map (fun z : A×(E×E)=>
      (Y z.1,(upperSpare p b (X z.1) z.2.1 z.2.2,upperLast p b (X z.1) z.2.1 z.2.2))) =
    (μ.prod ((stdGaussian E).prod γ)).map (fun z : A×(E×E)=>
      (Y z.1,join (u p b/r p b) (v p b/r p b) (spareRead p b (X z.1) z.2.1,z.2.2))) := by
  obtain ⟨⟨_,hr,hR,_⟩,_⟩ := numeric hp
  let a := t p/r p b
  let b' := -(eig p (b^2)/r p b)
  have hab : a^2+b'^2=1 := by dsimp [a,b']; field_simp; nlinarith only [hR]
  have hR0 := stdGaussian_prod_rotate (E:=E) a b' hab
  have h1 : MeasurePreserving (rotate (E:=E) a b') ((stdGaussian E).prod γ) ((stdGaussian E).prod γ) :=
    ⟨by fun_prop,hR0⟩
  have hQ := (MeasurePreserving.id μ).prod h1
  let F := fun z:A×(E×E)=>(Y z.1,join (u p b/r p b) (v p b/r p b) (spareRead p b (X z.1) z.2.1,z.2.2))
  have hF : Measurable F := by dsimp [F,join,spareRead]; fun_prop
  change _=(μ.prod ((stdGaussian E).prod γ)).map F
  calc
    _=((μ.prod ((stdGaussian E).prod γ)).map (Prod.map (id : A→A) (rotate a b'))).map F := by
      rw [Measure.map_map hF hQ.measurable]
      congr 1
      funext z
      exact congrArg (Prod.mk (Y z.1)) (build hp (X z.1) z.2.1 z.2.2)
    _=_ := by rw [hQ.map_eq]
end
end ColdStartV13.VisitTerminalSpareNativeLaw
#print axioms ColdStartV13.VisitTerminalSpareNativeLaw.law
