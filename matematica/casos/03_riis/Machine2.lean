import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Coin
def M2r : Word := [true,false,true,false,false,false,false,true,false]
def M2cl : Word → Nat
  | false::true::false::false::false::false::true::false::_ => 8
  | true::false::false::false::false::true::false::_ => 7
  | false::false::false::false::true::false::_ => 6
  | false::false::false::true::false::_ => 5
  | false::false::true::false::_ => 4
  | false::true::false::_ => 3
  | true::false::_ => 2
  | false::_ => 1
  | _ => 0
def M2advance : Nat → Bool → Option Nat
  | 0,false => some 1
  | 0,true => some 0
  | 1,false => some 1
  | 1,true => some 2
  | 2,false => some 3
  | 2,true => some 0
  | 3,false => some 4
  | 3,true => some 2
  | 4,false => some 5
  | 4,true => some 2
  | 5,false => some 6
  | 5,true => some 2
  | 6,false => some 1
  | 6,true => some 7
  | 7,false => some 8
  | 7,true => some 0
  | 8,false => some 4
  | 8,true => none
  | _,_ => none
def M2 : Machine := ⟨M2r,9,M2cl,M2advance⟩
theorem M2_ok : verified M2 := by unfold verified; decide
#print axioms M2_ok
end Coin
