import Ternary.KestrelCone

/-! Four integer bins recover all shell multiplicities of the actual core. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def omitted (o : I → Letter) (s t j : I) (x : Box 6) :=
  3-(spare o s x + spare o t x + spare o j x)
def profile (o : I → Letter) (s t j : I) (x : Box 6) (i : Nat) :=
  mark (omitted o s t j x) i
def bins (L : List (Box 6)) (o : I → Letter) (s t j : I) (i : Nat) :=
  total L (fun x => profile o s t j x i * core s t j x)
def col0 (k : Nat) := tri 1 1 1 1 1 1 k
def col1 (k : Nat) := tri 0 2 1 1 1 1 k
def col2 (k : Nat) := tri 0 2 0 2 1 1 k
def col3 (k : Nat) := tri 0 2 0 2 0 2 k

theorem core_flag (x : Box 6) (h : core s t j x ≠ 0) :
    front s t j x=3 ∧ back s t j x=0 ∧ core s t j x=1 := by
  by_cases y : front s t j x=3
  · by_cases p : back s t j x=0
    · exact ⟨y,p,by simp [core,heavy,rk,mark,y,p]⟩
    simp [core,rk,mark,p] at h
  simp [core,heavy,mark,y] at h

theorem core_columns (o : I → Letter) (s t j : I) (x : Box 6)
    (f : core s t j x ≠ 0) (k : Nat) :
    hits o s t j k x = col0 k * profile o s t j x 0 + col1 k * profile o s t j x 1 +
      col2 k * profile o s t j x 2 + col3 k * profile o s t j x 3 := by
  have on (i : I) (p : bit x i=1) : spare o i x=0 ∧ chosen o i x=2 ∨
      spare o i x=1 ∧ chosen o i x=1 := by
    have := spare_le o i x; have := choose_split o i x; omega
  obtain ⟨a,b,c⟩ := flag3 _ _ _ _ (core_flag x f).1
  rcases on s a with ⟨r,e⟩|⟨r,e⟩ <;>
    rcases on t b with ⟨y,q⟩|⟨y,q⟩ <;>
    rcases on j c with ⟨l,p⟩|⟨l,p⟩ <;>
    simp [hits,r,e,y,q,l,p,profile,omitted,mark,col0,col1,col2,col3,tri,along] <;> omega

theorem layer_core (L : List (Box 6)) (o : I → Letter) (s t j : I) (k : Nat) :
    layer o s t j k (cells L s t j (core s t j)) =
    col0 k * bins L o s t j 0 + col1 k * bins L o s t j 1 +
    col2 k * bins L o s t j 2 + col3 k * bins L o s t j 3 := by
  rw [layer_cells]
  simp only [bins,← total_scale,← total_plus]
  apply congrArg (total L); funext x
  by_cases z : core s t j x=0
  · simp [z]
  rw [core_columns o s t j x z k]
  simp only [Nat.add_mul,Nat.mul_assoc]

theorem core_sum (L : List (Box 6)) (o : I → Letter) (s t j : I) :
    total L (core s t j) =
    bins L o s t j 0 + bins L o s t j 1 + bins L o s t j 2 + bins L o s t j 3 := by
  simp only [bins,← total_plus]
  apply congrArg (total L); funext x
  have := (split_mark (omitted o s t j x) (Nat.sub_le _ _)).1
  simp only [profile,← Nat.add_mul,this,Nat.one_mul]

theorem mid_core (L : List (Box 6)) (o : I → Letter) (s t j : I) :
    mid o s t j (cells L s t j (core s t j)) = bins L o s t j 0 := by
  rw [← layer_mid,layer_core]
  change 1*_+0*_+0*_+0*_ = _
  simp

end Ternary.Kestrel
