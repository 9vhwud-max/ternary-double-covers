import Ternary.VioletBalance

/-! The ordinary pair and its two rank-two witnesses. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t b c i j : I} {u v : Letter}

theorem left_low (p : Frame L s u t b c i j) (h : Double L) (v : Letter) :
    inspect L s u t v wt0 = 0 ∧
    inspect L s u t v (col i) = 0 ∧ inspect L s u t v (col j) = 0 ∧
    ((inspect L s u t v wt1=3 ∧ inspect L s u t v (col b)=3 ∧ inspect L s u t v (col c)=0) ∨
     (inspect L s u t v wt1=5 ∧ inspect L s u t v (col b)=2 ∧ inspect L s u t v (col c)=3)) := by
  have z : Ration (fun w => inspect L s u t w wt0) 0 0 :=
    p.atA wt0 (fun _ b c i j => if b+c+i+j=0 then 1 else 0) (fun _ => rfl)
  have x : Ration (fun w => inspect L s u t w (col i)) 0 0 :=
    p.atA (col i) (fun _ b c i j => if b+c+i+j=1 then i else 0) (fun _ => rfl)
  have y : Ration (fun w => inspect L s u t w (col j)) 0 0 :=
    p.atA (col j) (fun _ b c i j => if b+c+i+j=1 then j else 0) (fun _ => rfl)
  have d : Ration (fun w => inspect L s u t w (col b)) 8 4 :=
    p.atA (col b) (fun _ b c i j => if b+c+i+j=1 then b else 0) (fun _ => rfl)
  have e : Ration (fun w => inspect L s u t w (col c)) 3 3 :=
    p.atA (col c) (fun _ b c i j => if b+c+i+j=1 then c else 0) (fun _ => rfl)
  obtain ⟨st,sb,sc,_,_,tb,tc,_⟩ := p.sep
  have g (w : Letter) : inspect L s u t w (col b)+inspect L s u t w (col c) =
      inspect L s u t w wt1 := by
    have q := balance p.sep L u w
    have := x.zero w; have := y.zero w
    omega
  exact ⟨z.zero v,x.zero v,y.zero v,tightA d e
    (fun w => (law h st u w).odd (z.zero w))
    (fun w => column h st sb tb (z.zero w))
    (fun w => column h st sc tc (z.zero w)) g v⟩

def traceA (L : List (Box 6)) (s : I) (u : Letter) (t : I) (v : Letter) (b k : I) :=
  inspect L s u t v (two k) = inspect L s u t v (elbow b k)

theorem end_c (p : Frame L s u t b c i j) (v : Letter) :
    traceA L s u t v b c := by
  let f : Probe := fun x k => if k=2 then bit x c*(1-bit x b) else 0
  have q : Ration (fun w => inspect L s u t w f) 0 0 :=
    p.atA f (fun _ b c i j => if b+c+i+j=2 then c*(1-b) else 0) (fun _ => rfl)
  have w : inspect L s u t v (two c) =
      inspect L s u t v (elbow b c) + inspect L s u t v f := by
    simp only [inspect,← total_plus]
    apply congrArg (total L); funext x
    simp only [two,elbow,f,← Nat.mul_add]
    have z : bit x b = 0 ∨ bit x b = 1 := by unfold bit; cases axis x b <;> simp [isPair]
    rcases z with z|z <;> simp only [z] <;> split <;> simp
  unfold traceA; rw [w,q.zero v,Nat.add_zero]

theorem far_i (p : Frame L s u t b c i j) (h : Double L) (v : Letter) :
    ¬traceA L s u t v b i := by
  have q : Ration (fun w => inspect L s u t w (elbow b i)) 0 0 :=
    p.atA (elbow b i) (fun _ b c i j => if b+c+i+j=2 then i*b else 0) (fun _ => rfl)
  obtain ⟨st,_,_,si,_,_,_,ti,_⟩ := p.sep
  obtain ⟨z,x,_,e⟩ := left_low p h v
  have a : inspect L s u t v wt1 ≤ 5 := by rcases e with e|e <;> omega
  exact fun r => (Nat.ne_of_gt (busy h st si ti z a x)) (r.trans (q.zero v))

end Ternary.Violet
