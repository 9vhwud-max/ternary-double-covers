import Ternary.HaloPureBasis

/-! A window price requiring purity only among marks and evenness of
the three line profiles of the second digit. -/
namespace Ternary.HaloPure
open Lower Chart EmberPattern FlarePick DawnMix
set_option maxHeartbeats 3000000

variable {d : Nat} {A M : List (Box (d+3))}

private def pad (s : Side) := if size s = 2 then s else Side.omitOne 0
private def bit (x : Window d) (b : Box (d+3)) : Tile :=
  (pad (first b), pad (second b), pad (third b), tailVol x b % 2)
private def keep (x : Window d) (b : Box (d+3)) : Tile :=
  (first b,second b,third b,tailVol x b)
private def half (x : Window d) (b : Box (d+3)) := tailVol x b / 2

private theorem full (A : List (Box (d+3))) (x : Window d) :
    wide (A.map (bit x)) u ∧ wide (A.map (bit x)) v ∧ wide (A.map (bit x)) w := by
  have e (s : Side) : size (pad s) = 2 := by
    unfold pad;split
    · assumption
    · decide
  simp [wide,bit,u,v,w,e]

private theorem sizeRule (s : Side) : size s ≤ 2 := by
  cases s with
  | one i | omitOne i => revert i;decide

private theorem digit (x : Window d)
    (zero : tax A first second third (tailVol x) = 0) (i j k : I) :
    arr (A.map (bit x)) u v w rate i j k +
      2*arr A first second third (half x) i j k = tr A x i j k := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have ee : singles (first b) (second b) (third b) * (tailVol x b%2) +
        tax A first second third (tailVol x) = 0 := (total_cons _ _ _).symm.trans zero
    have z := ih (by omega)
    have e : (u (bit x b)).hit i * (v (bit x b)).hit j * (w (bit x b)).hit k *
        rate (bit x b) = (first b).hit i * (second b).hit j * (third b).hit k * (tailVol x b%2) := by
      by_cases n : tailVol x b%2 = 0
      · simp [bit,rate,n]
      have s : singles (first b) (second b) (third b) = 0 :=
        (Nat.mul_eq_zero.mp (show singles (first b) (second b) (third b) *
          (tailVol x b%2) = 0 by omega)).resolve_right n
      have := sizeRule (first b);have := sizeRule (second b);have := sizeRule (third b)
      unfold singles at s
      simp only [bit,u,v,w,rate,pad,show size (first b)=2 by omega,
        show size (second b)=2 by omega,show size (third b)=2 by omega,ite_true]
    have t := congrArg (fun a => (first b).hit i * (second b).hit j * (third b).hit k * a)
      (Nat.mod_add_div (tailVol x b) 2)
    simp only [arr,tr,List.map_cons,total_cons,half] at z ⊢
    rw [e]
    grind

private theorem weights (A : List (Box (d+3))) (x : Window d) :
    marked (A.map (bit x)) rate = data x A ∧
    left (A.map (keep x)) u v w rate ≤ marked A (tailVol x) ∧
    tax (A.map (keep x)) u v w rate = tax A first second third (tailVol x) := by
  induction A with
  | nil => exact ⟨rfl,Nat.le_refl _,rfl⟩
  | cons b A ih =>
    simp only [marked,data,bit,keep,List.map_cons,total_cons,left,tax,rate,u,v,w] at ih ⊢
    unfold cheap at *
    split <;> omega

private theorem join (B C : List Tile) (g : Tile → Nat) :
    total (B++C) g = total B g + total C g := by simp [total]

private theorem masks (M : List (Box (d+3))) (x : Window d) (i j k : I) :
    arr (M.map (keep x)) u v w rate i j k = tr M x i j k := by
  simp [arr,tr,total,List.map_map,Function.comp_def,keep,u,v,w,rate]

/-- Transfer the capped price through a weighted pair-prefix list plus a
free even-line correction of the second digit. -/
theorem absorb (h : Mixed A M) (x : Window d) (L : List Tile) (F : Array3)
    (e : Balanced F) (a : wide L u ∧ wide L v ∧ wide L w) (k : marked L rate = data x A)
    (z : ∀ i j k, (arr L u v w rate i j k + 2*F i j k)%4 = tr A x i j k%4) :
    45 ≤ 3*min (data x A + marked M (tailVol x)) 9 + 2*tax M first second third (tailVol x) := by
  have c := completion F e
  have law : fits L (M.map (keep x) ++ basis F) u v w rate := by
    intro i j k
    have t : arr (M.map (keep x) ++ basis F) u v w rate i j k =
        tr M x i j k + arr (basis F) u v w rate i j k := by
      rw [←masks M x];exact join _ _ _
    rw [t]
    have q : (tr A x i j k + 2*tr M x i j k)%4 = 2 := rows h x i j k
    have := z i j k;have := c.1 i j k;omega
  have p := combined a.1 a.2.1 a.2.2 law
  have b := (prices a.1 a.2.1 a.2.2 law).1
  have g := (prices a.2.1 a.2.2 a.1 (turn law)).1
  have f := (prices a.2.2 a.1 a.2.1 (turn (turn law))).1
  have r := (toll (M.map (keep x) ++ basis F) u v w rate).1
  unfold planeSum at r
  have m := weights M x
  have l := c.2
  simp only [left,tax,join] at p l r m ⊢
  omega

theorem pureCap (h : Mixed A M) (x : Window d)
    (zero : tax A first second third (tailVol x) = 0)
    (hu : ∀ j k, lineVal A first second third (fun b => tailVol x b / 2) j k % 2 = 0)
    (hv : ∀ j k, lineVal A second third first (fun b => tailVol x b / 2) j k % 2 = 0)
    (hw : ∀ j k, lineVal A third first second (fun b => tailVol x b / 2) j k % 2 = 0) :
    45 ≤ 3*min (data x A + marked M (tailVol x)) 9 + 2*tax M first second third (tailVol x) := by
  let F := arr A first second third (half x)
  refine absorb h x (A.map (bit x)) F (balancedOfLines hu hv hw) (full A x)
    (weights A x).1 (fun i j k => ?_)
  exact congrArg (· % 4) (digit x zero i j k)

theorem purePrice (h : Mixed A M) (x : Window d)
    (zero : tax A first second third (tailVol x) = 0)
    (hu : ∀ j k, lineVal A first second third (fun b => tailVol x b / 2) j k % 2 = 0)
    (hv : ∀ j k, lineVal A second third first (fun b => tailVol x b / 2) j k % 2 = 0)
    (hw : ∀ j k, lineVal A third first second (fun b => tailVol x b / 2) j k % 2 = 0) :
    45 ≤ 3*(data x A + marked M (tailVol x)) + 2*tax M first second third (tailVol x) := by
  have := pureCap h x zero hu hv hw
  omega

end Ternary.HaloPure
