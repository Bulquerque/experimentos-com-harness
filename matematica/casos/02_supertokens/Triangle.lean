import MainResult
set_option autoImplicit false
namespace Supertokens.Triangle
private abbrev s0 : State := ⟨0,0,1,1⟩
private abbrev s1 : State := ⟨0,0,1,2⟩
private abbrev s2 : State := ⟨0,0,2,1⟩
private abbrev s3 : State := ⟨0,0,2,2⟩
private abbrev s4 : State := ⟨0,1,0,1⟩
private abbrev s5 : State := ⟨0,1,0,2⟩
private abbrev s6 : State := ⟨0,1,1,0⟩
private abbrev s7 : State := ⟨0,1,1,2⟩
private abbrev s8 : State := ⟨0,1,2,0⟩
private abbrev s9 : State := ⟨0,1,2,1⟩
private abbrev s10 : State := ⟨0,1,2,2⟩
private abbrev s11 : State := ⟨0,2,0,1⟩
private abbrev s12 : State := ⟨0,2,0,2⟩
private abbrev s13 : State := ⟨0,2,1,0⟩
private abbrev s14 : State := ⟨0,2,1,1⟩
private abbrev s15 : State := ⟨0,2,1,2⟩
private abbrev s16 : State := ⟨0,2,2,0⟩
private abbrev s17 : State := ⟨0,2,2,1⟩
private abbrev s18 : State := ⟨1,0,0,1⟩
private abbrev s19 : State := ⟨1,0,0,2⟩
private abbrev s20 : State := ⟨1,0,1,0⟩
private abbrev s21 : State := ⟨1,0,1,2⟩
private abbrev s22 : State := ⟨1,0,2,0⟩
private abbrev s23 : State := ⟨1,0,2,1⟩
private abbrev s24 : State := ⟨1,0,2,2⟩
private abbrev s25 : State := ⟨1,1,0,0⟩
private abbrev s26 : State := ⟨1,1,0,2⟩
private abbrev s27 : State := ⟨1,1,2,0⟩
private abbrev s28 : State := ⟨1,1,2,2⟩
private abbrev s29 : State := ⟨1,2,0,0⟩
private abbrev s30 : State := ⟨1,2,0,1⟩
private abbrev s31 : State := ⟨1,2,0,2⟩
private abbrev s32 : State := ⟨1,2,1,0⟩
private abbrev s33 : State := ⟨1,2,1,2⟩
private abbrev s34 : State := ⟨1,2,2,0⟩
private abbrev s35 : State := ⟨1,2,2,1⟩
private abbrev s36 : State := ⟨2,0,0,1⟩
private abbrev s37 : State := ⟨2,0,0,2⟩
private abbrev s38 : State := ⟨2,0,1,0⟩
private abbrev s39 : State := ⟨2,0,1,1⟩
private abbrev s40 : State := ⟨2,0,1,2⟩
private abbrev s41 : State := ⟨2,0,2,0⟩
private abbrev s42 : State := ⟨2,0,2,1⟩
private abbrev s43 : State := ⟨2,1,0,0⟩
private abbrev s44 : State := ⟨2,1,0,1⟩
private abbrev s45 : State := ⟨2,1,0,2⟩
private abbrev s46 : State := ⟨2,1,1,0⟩
private abbrev s47 : State := ⟨2,1,1,2⟩
private abbrev s48 : State := ⟨2,1,2,0⟩
private abbrev s49 : State := ⟨2,1,2,1⟩
private abbrev s50 : State := ⟨2,2,0,0⟩
private abbrev s51 : State := ⟨2,2,0,1⟩
private abbrev s52 : State := ⟨2,2,1,0⟩
private abbrev s53 : State := ⟨2,2,1,1⟩
private theorem vertexCases {P : State → Prop} {x : State} (gx : Good 1 x)
    (h0 : P s0)
    (h1 : P s1)
    (h2 : P s2)
    (h3 : P s3)
    (h4 : P s4)
    (h5 : P s5)
    (h6 : P s6)
    (h7 : P s7)
    (h8 : P s8)
    (h9 : P s9)
    (h10 : P s10)
    (h11 : P s11)
    (h12 : P s12)
    (h13 : P s13)
    (h14 : P s14)
    (h15 : P s15)
    (h16 : P s16)
    (h17 : P s17)
    (h18 : P s18)
    (h19 : P s19)
    (h20 : P s20)
    (h21 : P s21)
    (h22 : P s22)
    (h23 : P s23)
    (h24 : P s24)
    (h25 : P s25)
    (h26 : P s26)
    (h27 : P s27)
    (h28 : P s28)
    (h29 : P s29)
    (h30 : P s30)
    (h31 : P s31)
    (h32 : P s32)
    (h33 : P s33)
    (h34 : P s34)
    (h35 : P s35)
    (h36 : P s36)
    (h37 : P s37)
    (h38 : P s38)
    (h39 : P s39)
    (h40 : P s40)
    (h41 : P s41)
    (h42 : P s42)
    (h43 : P s43)
    (h44 : P s44)
    (h45 : P s45)
    (h46 : P s46)
    (h47 : P s47)
    (h48 : P s48)
    (h49 : P s49)
    (h50 : P s50)
    (h51 : P s51)
    (h52 : P s52)
    (h53 : P s53)
    : P x := by
  have enum (z : Int) (b : InBounds 1 z) : z=0 ∨ z=1 ∨ z=2 := by unfold InBounds at b; omega
  cases x with | mk a b c d =>
    have a0 : a=0 ∨ a=1 ∨ a=2 := enum a gx.1
    have b0 : b=0 ∨ b=1 ∨ b=2 := enum b gx.2.1
    have c0 : c=0 ∨ c=1 ∨ c=2 := enum c gx.2.2.1
    have d0 : d=0 ∨ d=1 ∨ d=2 := enum d gx.2.2.2.1
    rcases a0 with rfl|rfl|rfl <;> rcases b0 with rfl|rfl|rfl <;> rcases c0 with rfl|rfl|rfl <;> rcases d0 with rfl|rfl|rfl
    all_goals first | assumption | exact absurd gx (by decide)
private theorem e0_39 : Step 1 s0 s39 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e0_14 : Step 1 s0 s14 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e0_2 : Step 1 s0 s2 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e0_1 : Step 1 s0 s1 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e1_21 : Step 1 s1 s21 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e1_40 : Step 1 s1 s40 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e1_7 : Step 1 s1 s7 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e1_15 : Step 1 s1 s15 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e1_3 : Step 1 s1 s3 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e1_0 : Step 1 s1 s0 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e2_23 : Step 1 s2 s23 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e2_42 : Step 1 s2 s42 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e2_9 : Step 1 s2 s9 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e2_17 : Step 1 s2 s17 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e2_0 : Step 1 s2 s0 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e2_3 : Step 1 s2 s3 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e3_24 : Step 1 s3 s24 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e3_10 : Step 1 s3 s10 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e3_1 : Step 1 s3 s1 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e3_2 : Step 1 s3 s2 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e4_44 : Step 1 s4 s44 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e4_11 : Step 1 s4 s11 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e4_9 : Step 1 s4 s9 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e4_5 : Step 1 s4 s5 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e5_26 : Step 1 s5 s26 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e5_45 : Step 1 s5 s45 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e5_12 : Step 1 s5 s12 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e5_7 : Step 1 s5 s7 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e5_10 : Step 1 s5 s10 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e5_4 : Step 1 s5 s4 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e6_46 : Step 1 s6 s46 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e6_13 : Step 1 s6 s13 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e6_8 : Step 1 s6 s8 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e6_7 : Step 1 s6 s7 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e7_47 : Step 1 s7 s47 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e7_1 : Step 1 s7 s1 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e7_15 : Step 1 s7 s15 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e7_5 : Step 1 s7 s5 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e7_10 : Step 1 s7 s10 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e7_6 : Step 1 s7 s6 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e8_27 : Step 1 s8 s27 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e8_48 : Step 1 s8 s48 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e8_16 : Step 1 s8 s16 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e8_6 : Step 1 s8 s6 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e8_9 : Step 1 s8 s9 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e8_10 : Step 1 s8 s10 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e9_49 : Step 1 s9 s49 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e9_2 : Step 1 s9 s2 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e9_17 : Step 1 s9 s17 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e9_4 : Step 1 s9 s4 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e9_8 : Step 1 s9 s8 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e9_10 : Step 1 s9 s10 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e10_28 : Step 1 s10 s28 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e10_3 : Step 1 s10 s3 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e10_5 : Step 1 s10 s5 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e10_7 : Step 1 s10 s7 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e10_8 : Step 1 s10 s8 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e10_9 : Step 1 s10 s9 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e11_30 : Step 1 s11 s30 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e11_51 : Step 1 s11 s51 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e11_4 : Step 1 s11 s4 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e11_14 : Step 1 s11 s14 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e11_17 : Step 1 s11 s17 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e11_12 : Step 1 s11 s12 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e12_31 : Step 1 s12 s31 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e12_5 : Step 1 s12 s5 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e12_15 : Step 1 s12 s15 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e12_11 : Step 1 s12 s11 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e13_32 : Step 1 s13 s32 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e13_52 : Step 1 s13 s52 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e13_6 : Step 1 s13 s6 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e13_16 : Step 1 s13 s16 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e13_14 : Step 1 s13 s14 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e13_15 : Step 1 s13 s15 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e14_53 : Step 1 s14 s53 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e14_0 : Step 1 s14 s0 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e14_11 : Step 1 s14 s11 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e14_17 : Step 1 s14 s17 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e14_13 : Step 1 s14 s13 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e14_15 : Step 1 s14 s15 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e15_33 : Step 1 s15 s33 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e15_1 : Step 1 s15 s1 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e15_7 : Step 1 s15 s7 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e15_12 : Step 1 s15 s12 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e15_13 : Step 1 s15 s13 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e15_14 : Step 1 s15 s14 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e16_34 : Step 1 s16 s34 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e16_8 : Step 1 s16 s8 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e16_13 : Step 1 s16 s13 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e16_17 : Step 1 s16 s17 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e17_35 : Step 1 s17 s35 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e17_2 : Step 1 s17 s2 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e17_9 : Step 1 s17 s9 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e17_11 : Step 1 s17 s11 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e17_14 : Step 1 s17 s14 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e17_16 : Step 1 s17 s16 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e18_36 : Step 1 s18 s36 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e18_30 : Step 1 s18 s30 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e18_23 : Step 1 s18 s23 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e18_19 : Step 1 s18 s19 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e19_37 : Step 1 s19 s37 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e19_26 : Step 1 s19 s26 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e19_31 : Step 1 s19 s31 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e19_21 : Step 1 s19 s21 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e19_24 : Step 1 s19 s24 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e19_18 : Step 1 s19 s18 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e20_38 : Step 1 s20 s38 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e20_32 : Step 1 s20 s32 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e20_22 : Step 1 s20 s22 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e20_21 : Step 1 s20 s21 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e21_1 : Step 1 s21 s1 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e21_40 : Step 1 s21 s40 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e21_33 : Step 1 s21 s33 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e21_19 : Step 1 s21 s19 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e21_24 : Step 1 s21 s24 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e21_20 : Step 1 s21 s20 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e22_41 : Step 1 s22 s41 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e22_27 : Step 1 s22 s27 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e22_34 : Step 1 s22 s34 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e22_20 : Step 1 s22 s20 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e22_23 : Step 1 s22 s23 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e22_24 : Step 1 s22 s24 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e23_2 : Step 1 s23 s2 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e23_42 : Step 1 s23 s42 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e23_35 : Step 1 s23 s35 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e23_18 : Step 1 s23 s18 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e23_22 : Step 1 s23 s22 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e23_24 : Step 1 s23 s24 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e24_3 : Step 1 s24 s3 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e24_28 : Step 1 s24 s28 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e24_19 : Step 1 s24 s19 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e24_21 : Step 1 s24 s21 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e24_22 : Step 1 s24 s22 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e24_23 : Step 1 s24 s23 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e25_43 : Step 1 s25 s43 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e25_29 : Step 1 s25 s29 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e25_27 : Step 1 s25 s27 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e25_26 : Step 1 s25 s26 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e26_5 : Step 1 s26 s5 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e26_45 : Step 1 s26 s45 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e26_19 : Step 1 s26 s19 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e26_31 : Step 1 s26 s31 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e26_28 : Step 1 s26 s28 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e26_25 : Step 1 s26 s25 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e27_8 : Step 1 s27 s8 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e27_48 : Step 1 s27 s48 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e27_22 : Step 1 s27 s22 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e27_34 : Step 1 s27 s34 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e27_25 : Step 1 s27 s25 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e27_28 : Step 1 s27 s28 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e28_10 : Step 1 s28 s10 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e28_24 : Step 1 s28 s24 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e28_26 : Step 1 s28 s26 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e28_27 : Step 1 s28 s27 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e29_50 : Step 1 s29 s50 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e29_25 : Step 1 s29 s25 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e29_32 : Step 1 s29 s32 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e29_34 : Step 1 s29 s34 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e29_30 : Step 1 s29 s30 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e29_31 : Step 1 s29 s31 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e30_11 : Step 1 s30 s11 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e30_51 : Step 1 s30 s51 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e30_18 : Step 1 s30 s18 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e30_35 : Step 1 s30 s35 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e30_29 : Step 1 s30 s29 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e30_31 : Step 1 s30 s31 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e31_12 : Step 1 s31 s12 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e31_19 : Step 1 s31 s19 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e31_26 : Step 1 s31 s26 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e31_33 : Step 1 s31 s33 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e31_29 : Step 1 s31 s29 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e31_30 : Step 1 s31 s30 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e32_13 : Step 1 s32 s13 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e32_52 : Step 1 s32 s52 := Step.move _ .A 2 (by decide) (by decide) (by decide)
private theorem e32_20 : Step 1 s32 s20 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e32_29 : Step 1 s32 s29 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e32_34 : Step 1 s32 s34 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e32_33 : Step 1 s32 s33 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e33_15 : Step 1 s33 s15 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e33_21 : Step 1 s33 s21 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e33_31 : Step 1 s33 s31 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e33_32 : Step 1 s33 s32 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e34_16 : Step 1 s34 s16 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e34_22 : Step 1 s34 s22 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e34_27 : Step 1 s34 s27 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e34_29 : Step 1 s34 s29 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e34_32 : Step 1 s34 s32 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e34_35 : Step 1 s34 s35 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e35_17 : Step 1 s35 s17 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e35_23 : Step 1 s35 s23 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e35_30 : Step 1 s35 s30 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e35_34 : Step 1 s35 s34 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e36_18 : Step 1 s36 s18 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e36_44 : Step 1 s36 s44 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e36_51 : Step 1 s36 s51 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e36_39 : Step 1 s36 s39 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e36_42 : Step 1 s36 s42 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e36_37 : Step 1 s36 s37 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e37_19 : Step 1 s37 s19 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e37_45 : Step 1 s37 s45 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e37_40 : Step 1 s37 s40 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e37_36 : Step 1 s37 s36 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e38_20 : Step 1 s38 s20 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e38_46 : Step 1 s38 s46 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e38_52 : Step 1 s38 s52 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e38_41 : Step 1 s38 s41 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e38_39 : Step 1 s38 s39 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e38_40 : Step 1 s38 s40 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e39_0 : Step 1 s39 s0 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e39_53 : Step 1 s39 s53 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e39_36 : Step 1 s39 s36 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e39_42 : Step 1 s39 s42 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e39_38 : Step 1 s39 s38 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e39_40 : Step 1 s39 s40 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e40_1 : Step 1 s40 s1 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e40_21 : Step 1 s40 s21 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e40_47 : Step 1 s40 s47 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e40_37 : Step 1 s40 s37 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e40_38 : Step 1 s40 s38 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e40_39 : Step 1 s40 s39 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e41_22 : Step 1 s41 s22 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e41_48 : Step 1 s41 s48 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e41_38 : Step 1 s41 s38 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e41_42 : Step 1 s41 s42 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e42_2 : Step 1 s42 s2 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e42_23 : Step 1 s42 s23 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e42_49 : Step 1 s42 s49 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e42_36 : Step 1 s42 s36 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e42_39 : Step 1 s42 s39 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e42_41 : Step 1 s42 s41 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e43_25 : Step 1 s43 s25 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e43_50 : Step 1 s43 s50 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e43_46 : Step 1 s43 s46 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e43_48 : Step 1 s43 s48 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e43_44 : Step 1 s43 s44 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e43_45 : Step 1 s43 s45 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e44_4 : Step 1 s44 s4 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e44_36 : Step 1 s44 s36 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e44_51 : Step 1 s44 s51 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e44_49 : Step 1 s44 s49 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e44_43 : Step 1 s44 s43 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e44_45 : Step 1 s44 s45 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e45_5 : Step 1 s45 s5 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e45_26 : Step 1 s45 s26 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e45_37 : Step 1 s45 s37 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e45_47 : Step 1 s45 s47 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e45_43 : Step 1 s45 s43 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e45_44 : Step 1 s45 s44 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e46_6 : Step 1 s46 s6 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e46_38 : Step 1 s46 s38 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e46_52 : Step 1 s46 s52 := Step.move _ .B 2 (by decide) (by decide) (by decide)
private theorem e46_43 : Step 1 s46 s43 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e46_48 : Step 1 s46 s48 := Step.move _ .C 2 (by decide) (by decide) (by decide)
private theorem e46_47 : Step 1 s46 s47 := Step.move _ .D 2 (by decide) (by decide) (by decide)
private theorem e47_7 : Step 1 s47 s7 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e47_40 : Step 1 s47 s40 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e47_45 : Step 1 s47 s45 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e47_46 : Step 1 s47 s46 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e48_8 : Step 1 s48 s8 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e48_27 : Step 1 s48 s27 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e48_41 : Step 1 s48 s41 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e48_43 : Step 1 s48 s43 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e48_46 : Step 1 s48 s46 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e48_49 : Step 1 s48 s49 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e49_9 : Step 1 s49 s9 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e49_42 : Step 1 s49 s42 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e49_44 : Step 1 s49 s44 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e49_48 : Step 1 s49 s48 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e50_29 : Step 1 s50 s29 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e50_43 : Step 1 s50 s43 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e50_52 : Step 1 s50 s52 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e50_51 : Step 1 s50 s51 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e51_11 : Step 1 s51 s11 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e51_30 : Step 1 s51 s30 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e51_36 : Step 1 s51 s36 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e51_44 : Step 1 s51 s44 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e51_53 : Step 1 s51 s53 := Step.move _ .C 1 (by decide) (by decide) (by decide)
private theorem e51_50 : Step 1 s51 s50 := Step.move _ .D 0 (by decide) (by decide) (by decide)
private theorem e52_13 : Step 1 s52 s13 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e52_32 : Step 1 s52 s32 := Step.move _ .A 1 (by decide) (by decide) (by decide)
private theorem e52_38 : Step 1 s52 s38 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e52_46 : Step 1 s52 s46 := Step.move _ .B 1 (by decide) (by decide) (by decide)
private theorem e52_50 : Step 1 s52 s50 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e52_53 : Step 1 s52 s53 := Step.move _ .D 1 (by decide) (by decide) (by decide)
private theorem e53_14 : Step 1 s53 s14 := Step.move _ .A 0 (by decide) (by decide) (by decide)
private theorem e53_39 : Step 1 s53 s39 := Step.move _ .B 0 (by decide) (by decide) (by decide)
private theorem e53_51 : Step 1 s53 s51 := Step.move _ .C 0 (by decide) (by decide) (by decide)
private theorem e53_52 : Step 1 s53 s52 := Step.move _ .D 0 (by decide) (by decide) (by decide)
set_option maxHeartbeats 1800000
private theorem row0 (y : State) (gy : Good 1 y) : Within 1 s0 y := by
  apply vertexCases (P := fun z => Within 1 s0 z) gy
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e0_1 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e0_2 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e0_2 (Walk.cons e2_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_1 (Walk.cons e1_7 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_2 (Walk.cons e2_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_14 (Walk.cons e14_13 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e0_14 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e0_14 (Walk.cons e14_15 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_14 (Walk.cons e14_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_1 (Walk.cons e1_21 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_2 (Walk.cons e2_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e0_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_13 (Walk.cons e13_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e0_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.cons e35_34 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_39 (Walk.cons e39_38 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e0_39 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e0_39 (Walk.cons e39_40 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_39 (Walk.cons e39_42 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e0_39 (Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_38 (Walk.cons e38_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e0_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e0_39 (Walk.cons e39_53 (Walk.cons e53_51 (Walk.cons e51_50 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_53 (Walk.cons e53_51 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e0_39 (Walk.cons e39_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e0_39 (Walk.cons e39_53 (Walk.nil _))),by decide⟩
private theorem row1 (y : State) (gy : Good 1 y) : Within 1 s1 y := by
  apply vertexCases (P := fun z => Within 1 s1 z) gy
  · exact ⟨1,(Walk.cons e1_0 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e1_3 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e1_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_7 (Walk.cons e7_6 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e1_7 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_7 (Walk.cons e7_10 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e1_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_15 (Walk.cons e15_12 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e1_15 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e1_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_21 (Walk.cons e21_19 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_21 (Walk.cons e21_20 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e1_21 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.cons e26_25 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_28 (Walk.cons e28_27 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_40 (Walk.cons e40_37 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_40 (Walk.cons e40_38 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e1_40 (Walk.cons e40_39 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e1_40 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_47 (Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.cons e52_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e1_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e1_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row2 (y : State) (gy : Good 1 y) : Within 1 s2 y := by
  apply vertexCases (P := fun z => Within 1 s2 z) gy
  · exact ⟨1,(Walk.cons e2_0 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e2_3 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e2_9 (Walk.cons e9_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e2_9 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_17 (Walk.cons e17_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_17 (Walk.cons e17_16 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e2_17 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e2_23 (Walk.cons e23_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_23 (Walk.cons e23_22 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e2_23 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e2_23 (Walk.cons e23_24 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.cons e27_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e2_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_23 (Walk.cons e23_35 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e2_42 (Walk.cons e42_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_42 (Walk.cons e42_41 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e2_42 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e2_42 (Walk.cons e42_49 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.cons e51_50 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_53 (Walk.cons e53_52 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row3 (y : State) (gy : Good 1 y) : Within 1 s3 y := by
  apply vertexCases (P := fun z => Within 1 s3 z) gy
  · exact ⟨2,(Walk.cons e3_1 (Walk.cons e1_0 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e3_1 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e3_2 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_10 (Walk.cons e10_7 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e3_10 (Walk.cons e10_8 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e3_10 (Walk.cons e10_9 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e3_10 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e3_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_1 (Walk.cons e1_15 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_2 (Walk.cons e2_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_24 (Walk.cons e24_21 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e3_24 (Walk.cons e24_22 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e3_24 (Walk.cons e24_23 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e3_24 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e3_24 (Walk.cons e24_28 (Walk.cons e28_26 (Walk.cons e26_25 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_28 (Walk.cons e28_26 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_24 (Walk.cons e24_28 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_31 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e3_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_22 (Walk.cons e22_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_1 (Walk.cons e1_40 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e3_24 (Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e3_2 (Walk.cons e2_42 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_45 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e3_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.cons e47_46 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_8 (Walk.cons e8_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e3_10 (Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e3_24 (Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e3_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _))))),by decide⟩
private theorem row4 (y : State) (gy : Good 1 y) : Within 1 s4 y := by
  apply vertexCases (P := fun z => Within 1 s4 z) gy
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_9 (Walk.cons e9_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_9 (Walk.cons e9_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e4_5 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e4_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e4_9 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e4_11 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e4_11 (Walk.cons e11_12 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_11 (Walk.cons e11_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_11 (Walk.cons e11_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_5 (Walk.cons e5_26 (Walk.cons e26_19 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e4_5 (Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e4_9 (Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_9 (Walk.cons e9_2 (Walk.cons e2_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e4_9 (Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_5 (Walk.cons e5_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_9 (Walk.cons e9_8 (Walk.cons e8_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_9 (Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_11 (Walk.cons e11_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_44 (Walk.cons e44_43 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e4_44 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e4_44 (Walk.cons e44_45 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_44 (Walk.cons e44_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e4_44 (Walk.cons e44_51 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e4_44 (Walk.cons e44_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e4_44 (Walk.cons e44_51 (Walk.cons e51_53 (Walk.nil _)))),by decide⟩
private theorem row5 (y : State) (gy : Good 1 y) : Within 1 s5 y := by
  apply vertexCases (P := fun z => Within 1 s5 z) gy
  · exact ⟨3,(Walk.cons e5_7 (Walk.cons e7_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e5_10 (Walk.cons e10_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_10 (Walk.cons e10_3 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_4 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_7 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_10 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e5_12 (Walk.cons e12_11 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_12 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_12 (Walk.cons e12_15 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e5_10 (Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_26 (Walk.cons e26_25 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_26 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_26 (Walk.cons e26_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e5_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_37 (Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e5_45 (Walk.cons e45_43 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e5_45 (Walk.cons e45_44 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e5_45 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e5_45 (Walk.cons e45_47 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e5_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e5_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.cons e51_53 (Walk.nil _))))),by decide⟩
private theorem row6 (y : State) (gy : Good 1 y) : Within 1 s6 y := by
  apply vertexCases (P := fun z => Within 1 s6 z) gy
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e6_7 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e6_8 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e6_13 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e6_13 (Walk.cons e13_14 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e6_13 (Walk.cons e13_15 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e6_13 (Walk.cons e13_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e6_7 (Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_7 (Walk.cons e7_1 (Walk.cons e1_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_8 (Walk.cons e8_27 (Walk.cons e27_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e6_8 (Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e6_8 (Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_43 (Walk.cons e43_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_7 (Walk.cons e7_5 (Walk.cons e5_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e6_8 (Walk.cons e8_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_8 (Walk.cons e8_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e6_13 (Walk.cons e13_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e6_46 (Walk.cons e46_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e6_46 (Walk.cons e46_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e6_46 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e6_46 (Walk.cons e46_47 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e6_46 (Walk.cons e46_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_52 (Walk.cons e52_50 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e6_46 (Walk.cons e46_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e6_46 (Walk.cons e46_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e6_46 (Walk.cons e46_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row7 (y : State) (gy : Good 1 y) : Within 1 s7 y := by
  apply vertexCases (P := fun z => Within 1 s7 z) gy
  · exact ⟨2,(Walk.cons e7_1 (Walk.cons e1_0 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e7_1 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e7_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_1 (Walk.cons e1_3 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e7_5 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e7_6 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e7_10 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_15 (Walk.cons e15_12 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e7_15 (Walk.cons e15_13 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e7_15 (Walk.cons e15_14 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e7_15 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_1 (Walk.cons e1_21 (Walk.cons e21_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_5 (Walk.cons e5_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_5 (Walk.cons e5_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e7_10 (Walk.cons e10_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_10 (Walk.cons e10_28 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.cons e33_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e7_15 (Walk.cons e15_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_47 (Walk.cons e47_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e7_47 (Walk.cons e47_45 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e7_47 (Walk.cons e47_46 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e7_47 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_10 (Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e7_47 (Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _)))),by decide⟩
private theorem row8 (y : State) (gy : Good 1 y) : Within 1 s8 y := by
  apply vertexCases (P := fun z => Within 1 s8 z) gy
  · exact ⟨3,(Walk.cons e8_9 (Walk.cons e9_2 (Walk.cons e2_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e8_6 (Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e8_6 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e8_9 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e8_10 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e8_16 (Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e8_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e8_16 (Walk.cons e16_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e8_16 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e8_16 (Walk.cons e16_17 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e8_27 (Walk.cons e27_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e8_27 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e8_27 (Walk.cons e27_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_27 (Walk.cons e27_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e8_48 (Walk.cons e48_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e8_48 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e8_48 (Walk.cons e48_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_50 (Walk.cons e50_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e8_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e8_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.cons e52_53 (Walk.nil _))))),by decide⟩
private theorem row9 (y : State) (gy : Good 1 y) : Within 1 s9 y := by
  apply vertexCases (P := fun z => Within 1 s9 z) gy
  · exact ⟨2,(Walk.cons e9_2 (Walk.cons e2_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e9_2 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e9_2 (Walk.cons e2_3 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e9_4 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e9_8 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e9_10 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e9_17 (Walk.cons e17_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_17 (Walk.cons e17_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_17 (Walk.cons e17_16 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e9_17 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e9_8 (Walk.cons e8_27 (Walk.cons e27_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e9_4 (Walk.cons e4_5 (Walk.cons e5_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_8 (Walk.cons e8_27 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.cons e35_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_17 (Walk.cons e17_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_49 (Walk.cons e49_42 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_49 (Walk.cons e49_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e9_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e9_49 (Walk.cons e49_48 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e9_49 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_51 (Walk.cons e51_50 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e9_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_53 (Walk.nil _)))),by decide⟩
private theorem row10 (y : State) (gy : Good 1 y) : Within 1 s10 y := by
  apply vertexCases (P := fun z => Within 1 s10 z) gy
  · exact ⟨3,(Walk.cons e10_3 (Walk.cons e3_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_3 (Walk.cons e3_1 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_3 (Walk.cons e3_2 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e10_3 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e10_5 (Walk.cons e5_4 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e10_5 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e10_7 (Walk.cons e7_6 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e10_7 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e10_8 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e10_9 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e10_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_7 (Walk.cons e7_15 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_9 (Walk.cons e9_17 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_19 (Walk.cons e19_18 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_19 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_20 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_28 (Walk.cons e28_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_28 (Walk.cons e28_26 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_28 (Walk.cons e28_27 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e10_28 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e10_28 (Walk.cons e28_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e10_28 (Walk.cons e28_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_26 (Walk.cons e26_31 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e10_28 (Walk.cons e28_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_28 (Walk.cons e28_27 (Walk.cons e27_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_9 (Walk.cons e9_17 (Walk.cons e17_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e10_3 (Walk.cons e3_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e10_3 (Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e10_3 (Walk.cons e3_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e10_3 (Walk.cons e3_1 (Walk.cons e1_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_8 (Walk.cons e8_48 (Walk.cons e48_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_3 (Walk.cons e3_2 (Walk.cons e2_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e10_7 (Walk.cons e7_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_8 (Walk.cons e8_48 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e10_5 (Walk.cons e5_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e10_7 (Walk.cons e7_47 (Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _))))),by decide⟩
private theorem row11 (y : State) (gy : Good 1 y) : Within 1 s11 y := by
  apply vertexCases (P := fun z => Within 1 s11 z) gy
  · exact ⟨2,(Walk.cons e11_14 (Walk.cons e14_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_14 (Walk.cons e14_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_17 (Walk.cons e17_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e11_4 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e11_4 (Walk.cons e4_5 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_14 (Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_4 (Walk.cons e4_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e11_12 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e11_14 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e11_17 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.cons e26_28 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e11_30 (Walk.cons e30_29 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e11_30 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e11_30 (Walk.cons e30_31 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_30 (Walk.cons e30_35 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_51 (Walk.cons e51_50 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e11_51 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e11_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e11_51 (Walk.cons e51_53 (Walk.nil _))),by decide⟩
private theorem row12 (y : State) (gy : Good 1 y) : Within 1 s12 y := by
  apply vertexCases (P := fun z => Within 1 s12 z) gy
  · exact ⟨3,(Walk.cons e12_15 (Walk.cons e15_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_15 (Walk.cons e15_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e12_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_5 (Walk.cons e5_4 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e12_5 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_5 (Walk.cons e5_7 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_5 (Walk.cons e5_10 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e12_11 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e12_15 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e12_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_31 (Walk.cons e31_26 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e12_31 (Walk.cons e31_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_26 (Walk.cons e26_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_31 (Walk.cons e31_29 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e12_31 (Walk.cons e31_30 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e12_31 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_31 (Walk.cons e31_33 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_11 (Walk.cons e11_51 (Walk.cons e51_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e12_15 (Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e12_15 (Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_15 (Walk.cons e15_1 (Walk.cons e1_40 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e12_31 (Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e12_11 (Walk.cons e11_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e12_5 (Walk.cons e5_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e12_31 (Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e12_11 (Walk.cons e11_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e12_15 (Walk.cons e15_13 (Walk.cons e13_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e12_15 (Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _)))),by decide⟩
private theorem row13 (y : State) (gy : Good 1 y) : Within 1 s13 y := by
  apply vertexCases (P := fun z => Within 1 s13 z) gy
  · exact ⟨2,(Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_16 (Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_15 (Walk.cons e15_1 (Walk.cons e1_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_6 (Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e13_6 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e13_6 (Walk.cons e6_7 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e13_6 (Walk.cons e6_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e13_14 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e13_15 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e13_16 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_25 (Walk.cons e25_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.cons e27_28 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e13_32 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e13_32 (Walk.cons e32_33 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e13_32 (Walk.cons e32_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e13_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e13_52 (Walk.cons e52_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e13_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e13_52 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e13_52 (Walk.cons e52_53 (Walk.nil _))),by decide⟩
private theorem row14 (y : State) (gy : Good 1 y) : Within 1 s14 y := by
  apply vertexCases (P := fun z => Within 1 s14 z) gy
  · exact ⟨1,(Walk.cons e14_0 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e14_0 (Walk.cons e0_1 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e14_0 (Walk.cons e0_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_0 (Walk.cons e0_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e14_15 (Walk.cons e15_7 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_17 (Walk.cons e17_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e14_11 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e14_11 (Walk.cons e11_12 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e14_13 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e14_15 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e14_17 (Walk.cons e17_16 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e14_17 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_18 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_0 (Walk.cons e0_1 (Walk.cons e1_21 (Walk.cons e21_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_13 (Walk.cons e13_32 (Walk.cons e32_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e14_0 (Walk.cons e0_1 (Walk.cons e1_21 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_0 (Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_0 (Walk.cons e0_2 (Walk.cons e2_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_0 (Walk.cons e0_2 (Walk.cons e2_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e14_17 (Walk.cons e17_35 (Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_11 (Walk.cons e11_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_13 (Walk.cons e13_32 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_17 (Walk.cons e17_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_36 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_36 (Walk.cons e36_37 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_41 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_39 (Walk.cons e39_42 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_53 (Walk.cons e53_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_51 (Walk.cons e51_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_53 (Walk.cons e53_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_52 (Walk.cons e52_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e14_15 (Walk.cons e15_7 (Walk.cons e7_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e14_53 (Walk.cons e53_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e14_53 (Walk.cons e53_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e14_53 (Walk.cons e53_51 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e14_53 (Walk.cons e53_52 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e14_53 (Walk.nil _)),by decide⟩
private theorem row15 (y : State) (gy : Good 1 y) : Within 1 s15 y := by
  apply vertexCases (P := fun z => Within 1 s15 z) gy
  · exact ⟨2,(Walk.cons e15_1 (Walk.cons e1_0 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e15_1 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e15_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_1 (Walk.cons e1_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_7 (Walk.cons e7_5 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e15_7 (Walk.cons e7_6 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e15_7 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_7 (Walk.cons e7_10 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e15_12 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e15_13 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e15_14 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_21 (Walk.cons e21_24 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_26 (Walk.cons e26_25 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e15_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_33 (Walk.cons e33_31 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e15_33 (Walk.cons e33_32 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e15_33 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e15_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e15_1 (Walk.cons e1_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.cons e47_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e15_7 (Walk.cons e7_47 (Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e15_13 (Walk.cons e13_52 (Walk.cons e52_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e15_12 (Walk.cons e12_11 (Walk.cons e11_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e15_13 (Walk.cons e13_52 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _))),by decide⟩
private theorem row16 (y : State) (gy : Good 1 y) : Within 1 s16 y := by
  apply vertexCases (P := fun z => Within 1 s16 z) gy
  · exact ⟨3,(Walk.cons e16_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e16_8 (Walk.cons e8_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e16_8 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e16_8 (Walk.cons e8_9 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e16_8 (Walk.cons e8_10 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e16_13 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e16_17 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_27 (Walk.cons e27_25 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e16_34 (Walk.cons e34_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e16_34 (Walk.cons e34_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e16_34 (Walk.cons e34_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e16_34 (Walk.cons e34_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e16_34 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e16_34 (Walk.cons e34_35 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e16_17 (Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e16_13 (Walk.cons e13_52 (Walk.cons e52_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e16_13 (Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e16_13 (Walk.cons e13_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_22 (Walk.cons e22_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_17 (Walk.cons e17_2 (Walk.cons e2_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_8 (Walk.cons e8_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_34 (Walk.cons e34_29 (Walk.cons e29_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e16_17 (Walk.cons e17_11 (Walk.cons e11_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e16_13 (Walk.cons e13_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e16_13 (Walk.cons e13_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row17 (y : State) (gy : Good 1 y) : Within 1 s17 y := by
  apply vertexCases (P := fun z => Within 1 s17 z) gy
  · exact ⟨2,(Walk.cons e17_2 (Walk.cons e2_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e17_2 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e17_2 (Walk.cons e2_3 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e17_9 (Walk.cons e9_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_9 (Walk.cons e9_8 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e17_9 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e17_9 (Walk.cons e9_10 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e17_11 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e17_14 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e17_16 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_35 (Walk.cons e35_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_35 (Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e17_14 (Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_35 (Walk.cons e35_34 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e17_35 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_2 (Walk.cons e2_42 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.cons e49_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_9 (Walk.cons e9_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_11 (Walk.cons e11_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_11 (Walk.cons e11_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e17_14 (Walk.cons e14_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e17_14 (Walk.cons e14_53 (Walk.nil _))),by decide⟩
private theorem row18 (y : State) (gy : Good 1 y) : Within 1 s18 y := by
  apply vertexCases (P := fun z => Within 1 s18 z) gy
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_39 (Walk.cons e39_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_19 (Walk.cons e19_21 (Walk.cons e21_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_23 (Walk.cons e23_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_23 (Walk.cons e23_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_19 (Walk.cons e19_26 (Walk.cons e26_5 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e18_19 (Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e18_23 (Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e18_23 (Walk.cons e23_2 (Walk.cons e2_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e18_23 (Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e18_19 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e18_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e18_23 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_30 (Walk.cons e30_29 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e18_30 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e18_30 (Walk.cons e30_31 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_30 (Walk.cons e30_35 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e18_36 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e18_36 (Walk.cons e36_37 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_36 (Walk.cons e36_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_36 (Walk.cons e36_42 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e18_36 (Walk.cons e36_51 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e18_36 (Walk.cons e36_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e18_36 (Walk.cons e36_51 (Walk.cons e51_53 (Walk.nil _)))),by decide⟩
private theorem row19 (y : State) (gy : Good 1 y) : Within 1 s19 y := by
  apply vertexCases (P := fun z => Within 1 s19 z) gy
  · exact ⟨3,(Walk.cons e19_21 (Walk.cons e21_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_21 (Walk.cons e21_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e19_24 (Walk.cons e24_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_24 (Walk.cons e24_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e19_26 (Walk.cons e26_5 (Walk.cons e5_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.cons e12_15 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e19_31 (Walk.cons e31_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e19_18 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e19_21 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e19_24 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e19_26 (Walk.cons e26_25 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e19_26 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e19_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_26 (Walk.cons e26_28 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e19_31 (Walk.cons e31_29 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e19_31 (Walk.cons e31_30 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e19_31 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_31 (Walk.cons e31_33 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_37 (Walk.cons e37_36 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e19_37 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_37 (Walk.cons e37_40 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e19_24 (Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e19_37 (Walk.cons e37_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e19_37 (Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _))))),by decide⟩
private theorem row20 (y : State) (gy : Good 1 y) : Within 1 s20 y := by
  apply vertexCases (P := fun z => Within 1 s20 z) gy
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e20_21 (Walk.cons e21_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_22 (Walk.cons e22_23 (Walk.cons e23_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_22 (Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e20_21 (Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_21 (Walk.cons e21_1 (Walk.cons e1_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_22 (Walk.cons e22_27 (Walk.cons e27_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e20_22 (Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e20_22 (Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e20_32 (Walk.cons e32_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e20_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e20_21 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e20_22 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e20_22 (Walk.cons e22_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_22 (Walk.cons e22_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e20_32 (Walk.cons e32_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e20_32 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e20_32 (Walk.cons e32_33 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e20_32 (Walk.cons e32_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e20_38 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e20_38 (Walk.cons e38_39 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e20_38 (Walk.cons e38_40 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e20_38 (Walk.cons e38_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e20_38 (Walk.cons e38_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_52 (Walk.cons e52_50 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e20_38 (Walk.cons e38_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e20_38 (Walk.cons e38_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e20_38 (Walk.cons e38_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row21 (y : State) (gy : Good 1 y) : Within 1 s21 y := by
  apply vertexCases (P := fun z => Within 1 s21 z) gy
  · exact ⟨2,(Walk.cons e21_1 (Walk.cons e1_0 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e21_1 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_1 (Walk.cons e1_3 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e21_19 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e21_20 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e21_24 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e21_19 (Walk.cons e19_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e21_24 (Walk.cons e24_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_24 (Walk.cons e24_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_33 (Walk.cons e33_31 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e21_33 (Walk.cons e33_32 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e21_33 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e21_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_24 (Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_40 (Walk.cons e40_37 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e21_40 (Walk.cons e40_38 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e21_40 (Walk.cons e40_39 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e21_40 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.cons e47_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_47 (Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.cons e52_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e21_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e21_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row22 (y : State) (gy : Good 1 y) : Within 1 s22 y := by
  apply vertexCases (P := fun z => Within 1 s22 z) gy
  · exact ⟨3,(Walk.cons e22_23 (Walk.cons e23_2 (Walk.cons e2_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_20 (Walk.cons e20_21 (Walk.cons e21_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e22_23 (Walk.cons e23_2 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.cons e16_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e22_20 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e22_23 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e22_24 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e22_27 (Walk.cons e27_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e22_27 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e22_27 (Walk.cons e27_28 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e22_34 (Walk.cons e34_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e22_34 (Walk.cons e34_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e22_34 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e22_34 (Walk.cons e34_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e22_41 (Walk.cons e41_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e22_41 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e22_41 (Walk.cons e41_42 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_50 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_52 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_52 (Walk.cons e52_53 (Walk.nil _))))),by decide⟩
private theorem row23 (y : State) (gy : Good 1 y) : Within 1 s23 y := by
  apply vertexCases (P := fun z => Within 1 s23 z) gy
  · exact ⟨2,(Walk.cons e23_2 (Walk.cons e2_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e23_2 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e23_2 (Walk.cons e2_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_2 (Walk.cons e2_17 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e23_18 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e23_22 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e23_24 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e23_22 (Walk.cons e22_27 (Walk.cons e27_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e23_18 (Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_35 (Walk.cons e35_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e23_35 (Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e23_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_35 (Walk.cons e35_34 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e23_35 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e23_42 (Walk.cons e42_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_42 (Walk.cons e42_41 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e23_42 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e23_42 (Walk.cons e42_49 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.cons e51_50 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_53 (Walk.cons e53_52 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row24 (y : State) (gy : Good 1 y) : Within 1 s24 y := by
  apply vertexCases (P := fun z => Within 1 s24 z) gy
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_3 (Walk.cons e3_1 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_3 (Walk.cons e3_2 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e24_3 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_5 (Walk.cons e5_4 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_5 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_7 (Walk.cons e7_6 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_3 (Walk.cons e3_10 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e24_3 (Walk.cons e3_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e24_3 (Walk.cons e3_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e24_3 (Walk.cons e3_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_1 (Walk.cons e1_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_22 (Walk.cons e22_34 (Walk.cons e34_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_3 (Walk.cons e3_2 (Walk.cons e2_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_19 (Walk.cons e19_18 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e24_19 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e24_21 (Walk.cons e21_20 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e24_21 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e24_22 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e24_23 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e24_28 (Walk.cons e28_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_28 (Walk.cons e28_26 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_28 (Walk.cons e28_27 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e24_28 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_19 (Walk.cons e19_31 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e24_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_22 (Walk.cons e22_34 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e24_19 (Walk.cons e19_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e24_23 (Walk.cons e23_42 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e24_28 (Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e24_28 (Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_28 (Walk.cons e28_26 (Walk.cons e26_45 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e24_28 (Walk.cons e28_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_28 (Walk.cons e28_27 (Walk.cons e27_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e24_23 (Walk.cons e23_42 (Walk.cons e42_49 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e24_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e24_19 (Walk.cons e19_37 (Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _))))),by decide⟩
private theorem row25 (y : State) (gy : Good 1 y) : Within 1 s25 y := by
  apply vertexCases (P := fun z => Within 1 s25 z) gy
  · exact ⟨5,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e25_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_26 (Walk.cons e26_5 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_27 (Walk.cons e27_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_30 (Walk.cons e30_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e25_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.cons e16_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_26 (Walk.cons e26_19 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_27 (Walk.cons e27_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e25_26 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e25_27 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e25_27 (Walk.cons e27_28 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e25_29 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e25_29 (Walk.cons e29_30 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e25_29 (Walk.cons e29_31 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_29 (Walk.cons e29_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_29 (Walk.cons e29_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_44 (Walk.cons e44_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e25_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e25_43 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e25_43 (Walk.cons e43_44 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e25_43 (Walk.cons e43_45 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_43 (Walk.cons e43_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e25_43 (Walk.cons e43_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e25_43 (Walk.cons e43_50 (Walk.cons e50_52 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e25_43 (Walk.cons e43_50 (Walk.cons e50_52 (Walk.cons e52_53 (Walk.nil _))))),by decide⟩
private theorem row26 (y : State) (gy : Good 1 y) : Within 1 s26 y := by
  apply vertexCases (P := fun z => Within 1 s26 z) gy
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.cons e1_0 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_3 (Walk.cons e3_2 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_5 (Walk.cons e5_4 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_5 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_5 (Walk.cons e5_7 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e26_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e26_19 (Walk.cons e19_18 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_19 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e26_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_19 (Walk.cons e19_24 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_25 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_28 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_31 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e26_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_31 (Walk.cons e31_33 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e26_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.cons e37_40 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_37 (Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e26_45 (Walk.cons e45_43 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e26_45 (Walk.cons e45_44 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e26_45 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e26_45 (Walk.cons e45_47 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e26_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e26_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.cons e51_53 (Walk.nil _))))),by decide⟩
private theorem row27 (y : State) (gy : Good 1 y) : Within 1 s27 y := by
  apply vertexCases (P := fun z => Within 1 s27 z) gy
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.cons e2_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e27_8 (Walk.cons e8_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e27_8 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_8 (Walk.cons e8_9 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e27_8 (Walk.cons e8_10 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_8 (Walk.cons e8_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e27_22 (Walk.cons e22_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e27_22 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e27_25 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e27_28 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_34 (Walk.cons e34_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e27_34 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_34 (Walk.cons e34_35 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e27_48 (Walk.cons e48_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e27_48 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e27_48 (Walk.cons e48_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_50 (Walk.cons e50_51 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e27_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e27_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.cons e52_53 (Walk.nil _))))),by decide⟩
private theorem row28 (y : State) (gy : Good 1 y) : Within 1 s28 y := by
  apply vertexCases (P := fun z => Within 1 s28 z) gy
  · exact ⟨4,(Walk.cons e28_10 (Walk.cons e10_3 (Walk.cons e3_1 (Walk.cons e1_0 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_3 (Walk.cons e3_1 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_10 (Walk.cons e10_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_10 (Walk.cons e10_5 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e28_10 (Walk.cons e10_8 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e28_10 (Walk.cons e10_9 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e28_10 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e28_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_9 (Walk.cons e9_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_24 (Walk.cons e24_19 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e28_24 (Walk.cons e24_22 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e28_24 (Walk.cons e24_23 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e28_24 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e28_26 (Walk.cons e26_25 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e28_26 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e28_27 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e28_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_26 (Walk.cons e26_31 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_27 (Walk.cons e27_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e28_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.cons e37_36 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_21 (Walk.cons e21_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_24 (Walk.cons e24_23 (Walk.cons e23_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_26 (Walk.cons e26_45 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e28_27 (Walk.cons e27_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e28_10 (Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e28_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e28_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e28_10 (Walk.cons e10_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _)))))),by decide⟩
private theorem row29 (y : State) (gy : Good 1 y) : Within 1 s29 y := by
  apply vertexCases (P := fun z => Within 1 s29 z) gy
  · exact ⟨4,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e29_34 (Walk.cons e34_16 (Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e29_30 (Walk.cons e30_11 (Walk.cons e11_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_25 (Walk.cons e25_26 (Walk.cons e26_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_6 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_25 (Walk.cons e25_26 (Walk.cons e26_5 (Walk.cons e5_7 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e29_25 (Walk.cons e25_27 (Walk.cons e27_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_25 (Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e29_25 (Walk.cons e25_27 (Walk.cons e27_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e29_30 (Walk.cons e30_11 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_32 (Walk.cons e32_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_34 (Walk.cons e34_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_31 (Walk.cons e31_19 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e29_34 (Walk.cons e34_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e29_25 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e29_25 (Walk.cons e25_26 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_25 (Walk.cons e25_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_25 (Walk.cons e25_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e29_30 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e29_31 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e29_32 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e29_32 (Walk.cons e32_33 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e29_34 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e29_34 (Walk.cons e34_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_51 (Walk.cons e51_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_31 (Walk.cons e31_19 (Walk.cons e19_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_52 (Walk.cons e52_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_50 (Walk.cons e50_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e29_50 (Walk.cons e50_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_41 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_50 (Walk.cons e50_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_46 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_46 (Walk.cons e46_47 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_48 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e29_50 (Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_49 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e29_50 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e29_50 (Walk.cons e50_51 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e29_50 (Walk.cons e50_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e29_50 (Walk.cons e50_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row30 (y : State) (gy : Good 1 y) : Within 1 s30 y := by
  apply vertexCases (P := fun z => Within 1 s30 z) gy
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_0 (Walk.cons e0_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.cons e2_3 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e30_11 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e30_11 (Walk.cons e11_12 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e30_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_11 (Walk.cons e11_17 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e30_18 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e30_18 (Walk.cons e18_19 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e30_18 (Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_18 (Walk.cons e18_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_35 (Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e30_31 (Walk.cons e31_26 (Walk.cons e26_28 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e30_29 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e30_31 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e30_35 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_51 (Walk.cons e51_50 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e30_51 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e30_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e30_51 (Walk.cons e51_53 (Walk.nil _))),by decide⟩
private theorem row31 (y : State) (gy : Good 1 y) : Within 1 s31 y := by
  apply vertexCases (P := fun z => Within 1 s31 z) gy
  · exact ⟨4,(Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_1 (Walk.cons e1_0 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e31_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_5 (Walk.cons e5_10 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_12 (Walk.cons e12_11 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e31_12 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_12 (Walk.cons e12_15 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e31_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_19 (Walk.cons e19_18 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e31_19 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_19 (Walk.cons e19_21 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_19 (Walk.cons e19_24 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e31_26 (Walk.cons e26_25 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e31_26 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e31_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_26 (Walk.cons e26_28 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e31_29 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e31_30 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e31_33 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.cons e37_40 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e31_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.cons e22_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e31_19 (Walk.cons e19_37 (Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e31_30 (Walk.cons e30_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e31_33 (Walk.cons e33_32 (Walk.cons e32_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e31_30 (Walk.cons e30_51 (Walk.cons e51_53 (Walk.nil _)))),by decide⟩
private theorem row32 (y : State) (gy : Good 1 y) : Within 1 s32 y := by
  apply vertexCases (P := fun z => Within 1 s32 z) gy
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.cons e1_3 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e32_13 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e32_13 (Walk.cons e13_14 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e32_13 (Walk.cons e13_15 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e32_13 (Walk.cons e13_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_29 (Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e32_20 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e32_20 (Walk.cons e20_21 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e32_20 (Walk.cons e20_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e32_29 (Walk.cons e29_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_29 (Walk.cons e29_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_34 (Walk.cons e34_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e32_29 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e32_33 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e32_34 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e32_52 (Walk.cons e52_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e32_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e32_52 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e32_52 (Walk.cons e52_53 (Walk.nil _))),by decide⟩
private theorem row33 (y : State) (gy : Good 1 y) : Within 1 s33 y := by
  apply vertexCases (P := fun z => Within 1 s33 z) gy
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_15 (Walk.cons e15_1 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e33_15 (Walk.cons e15_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_1 (Walk.cons e1_3 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_15 (Walk.cons e15_12 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e33_15 (Walk.cons e15_13 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e33_15 (Walk.cons e15_14 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e33_15 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_21 (Walk.cons e21_19 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e33_21 (Walk.cons e21_20 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e33_21 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_21 (Walk.cons e21_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e33_31 (Walk.cons e31_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_31 (Walk.cons e31_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e33_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e33_31 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e33_32 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e33_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e33_21 (Walk.cons e21_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e33_31 (Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_43 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e33_31 (Walk.cons e31_26 (Walk.cons e26_45 (Walk.cons e45_44 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_31 (Walk.cons e31_26 (Walk.cons e26_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_32 (Walk.cons e32_52 (Walk.cons e52_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_47 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e33_32 (Walk.cons e32_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e33_15 (Walk.cons e15_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.cons e9_49 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e33_31 (Walk.cons e31_29 (Walk.cons e29_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e33_31 (Walk.cons e31_30 (Walk.cons e30_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e33_32 (Walk.cons e32_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e33_15 (Walk.cons e15_14 (Walk.cons e14_53 (Walk.nil _)))),by decide⟩
private theorem row34 (y : State) (gy : Good 1 y) : Within 1 s34 y := by
  apply vertexCases (P := fun z => Within 1 s34 z) gy
  · exact ⟨4,(Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_29 (Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e34_16 (Walk.cons e16_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e34_16 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e34_16 (Walk.cons e16_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e34_22 (Walk.cons e22_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e34_22 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e34_22 (Walk.cons e22_23 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e34_22 (Walk.cons e22_24 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e34_27 (Walk.cons e27_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e34_27 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e34_27 (Walk.cons e27_28 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e34_29 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e34_32 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e34_35 (Walk.nil _)),by decide⟩
  · exact ⟨4,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.cons e19_37 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.cons e41_38 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_22 (Walk.cons e22_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_43 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e34_29 (Walk.cons e29_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_29 (Walk.cons e29_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e34_32 (Walk.cons e32_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e34_32 (Walk.cons e32_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row35 (y : State) (gy : Good 1 y) : Within 1 s35 y := by
  apply vertexCases (P := fun z => Within 1 s35 z) gy
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_2 (Walk.cons e2_0 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e35_17 (Walk.cons e17_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e35_17 (Walk.cons e17_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_17 (Walk.cons e17_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_17 (Walk.cons e17_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_17 (Walk.cons e17_16 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e35_17 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e35_23 (Walk.cons e23_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_23 (Walk.cons e23_22 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e35_23 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e35_23 (Walk.cons e23_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e35_30 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e35_34 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_39 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_23 (Walk.cons e23_42 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e35_30 (Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e35_30 (Walk.cons e30_51 (Walk.cons e51_44 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e35_30 (Walk.cons e30_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e35_34 (Walk.cons e34_27 (Walk.cons e27_48 (Walk.cons e48_46 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.cons e7_47 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e35_34 (Walk.cons e34_27 (Walk.cons e27_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_9 (Walk.cons e9_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_30 (Walk.cons e30_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e35_30 (Walk.cons e30_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e35_34 (Walk.cons e34_32 (Walk.cons e32_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e35_17 (Walk.cons e17_14 (Walk.cons e14_53 (Walk.nil _)))),by decide⟩
private theorem row36 (y : State) (gy : Good 1 y) : Within 1 s36 y := by
  apply vertexCases (P := fun z => Within 1 s36 z) gy
  · exact ⟨2,(Walk.cons e36_39 (Walk.cons e39_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_39 (Walk.cons e39_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_42 (Walk.cons e42_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_42 (Walk.cons e42_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.cons e4_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_44 (Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e36_18 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e36_18 (Walk.cons e18_19 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_39 (Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_18 (Walk.cons e18_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e36_18 (Walk.cons e18_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e36_37 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e36_39 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e36_42 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e36_44 (Walk.cons e44_43 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e36_44 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e36_44 (Walk.cons e44_45 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e36_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_44 (Walk.cons e44_49 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e36_51 (Walk.cons e51_50 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e36_51 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e36_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e36_51 (Walk.cons e51_53 (Walk.nil _))),by decide⟩
private theorem row37 (y : State) (gy : Good 1 y) : Within 1 s37 y := by
  apply vertexCases (P := fun z => Within 1 s37 z) gy
  · exact ⟨3,(Walk.cons e37_40 (Walk.cons e40_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_40 (Walk.cons e40_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e37_36 (Walk.cons e36_42 (Walk.cons e42_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_24 (Walk.cons e24_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_5 (Walk.cons e5_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_36 (Walk.cons e36_51 (Walk.cons e51_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e37_40 (Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e37_40 (Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e37_40 (Walk.cons e40_1 (Walk.cons e1_15 (Walk.nil _)))),by decide⟩
  · exact ⟨5,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _)))))),by decide⟩
  · exact ⟨4,(Walk.cons e37_36 (Walk.cons e36_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e37_19 (Walk.cons e19_18 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e37_19 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_19 (Walk.cons e19_21 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_19 (Walk.cons e19_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_19 (Walk.cons e19_26 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e37_19 (Walk.cons e19_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_26 (Walk.cons e26_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e37_19 (Walk.cons e19_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e37_36 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e37_40 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e37_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e37_45 (Walk.cons e45_43 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e37_45 (Walk.cons e45_44 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e37_45 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_45 (Walk.cons e45_47 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e37_40 (Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e37_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row38 (y : State) (gy : Good 1 y) : Within 1 s38 y := by
  apply vertexCases (P := fun z => Within 1 s38 z) gy
  · exact ⟨2,(Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e38_40 (Walk.cons e40_1 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_41 (Walk.cons e41_42 (Walk.cons e42_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_40 (Walk.cons e40_1 (Walk.cons e1_3 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.cons e6_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e38_46 (Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e38_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e38_20 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e38_20 (Walk.cons e20_21 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e38_20 (Walk.cons e20_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_25 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_27 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_27 (Walk.cons e27_28 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e38_20 (Walk.cons e20_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e38_39 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e38_40 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e38_41 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e38_46 (Walk.cons e46_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e38_46 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e38_46 (Walk.cons e46_47 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e38_46 (Walk.cons e46_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e38_52 (Walk.cons e52_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e38_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e38_52 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e38_52 (Walk.cons e52_53 (Walk.nil _))),by decide⟩
private theorem row39 (y : State) (gy : Good 1 y) : Within 1 s39 y := by
  apply vertexCases (P := fun z => Within 1 s39 z) gy
  · exact ⟨1,(Walk.cons e39_0 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e39_0 (Walk.cons e0_1 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e39_0 (Walk.cons e0_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_4 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_0 (Walk.cons e0_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_38 (Walk.cons e38_46 (Walk.cons e46_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_1 (Walk.cons e1_7 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_0 (Walk.cons e0_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_2 (Walk.cons e2_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_0 (Walk.cons e0_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_11 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_11 (Walk.cons e11_12 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_17 (Walk.cons e17_16 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_0 (Walk.cons e0_14 (Walk.cons e14_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_36 (Walk.cons e36_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e39_40 (Walk.cons e40_21 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e39_36 (Walk.cons e36_18 (Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e39_53 (Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_53 (Walk.cons e53_51 (Walk.cons e51_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_53 (Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_53 (Walk.cons e53_52 (Walk.cons e52_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e39_40 (Walk.cons e40_21 (Walk.cons e21_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e39_53 (Walk.cons e53_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_35 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e39_36 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e39_36 (Walk.cons e36_37 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e39_38 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e39_40 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e39_42 (Walk.cons e42_41 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e39_42 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_36 (Walk.cons e36_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_36 (Walk.cons e36_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_38 (Walk.cons e38_46 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_42 (Walk.cons e42_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e39_53 (Walk.cons e53_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e39_53 (Walk.cons e53_51 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e39_53 (Walk.cons e53_52 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e39_53 (Walk.nil _)),by decide⟩
private theorem row40 (y : State) (gy : Good 1 y) : Within 1 s40 y := by
  apply vertexCases (P := fun z => Within 1 s40 z) gy
  · exact ⟨2,(Walk.cons e40_1 (Walk.cons e1_0 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e40_1 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_1 (Walk.cons e1_3 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_7 (Walk.cons e7_10 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e40_1 (Walk.cons e1_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_21 (Walk.cons e21_19 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e40_21 (Walk.cons e21_20 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e40_21 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.cons e26_25 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_19 (Walk.cons e19_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_28 (Walk.cons e28_27 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.cons e33_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_33 (Walk.cons e33_32 (Walk.cons e32_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.cons e23_35 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e40_37 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e40_38 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e40_39 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_47 (Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_47 (Walk.cons e47_45 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e40_47 (Walk.cons e47_46 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e40_47 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e40_47 (Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_38 (Walk.cons e38_52 (Walk.cons e52_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e40_37 (Walk.cons e37_36 (Walk.cons e36_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e40_38 (Walk.cons e38_52 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _))),by decide⟩
private theorem row41 (y : State) (gy : Good 1 y) : Within 1 s41 y := by
  apply vertexCases (P := fun z => Within 1 s41 z) gy
  · exact ⟨3,(Walk.cons e41_38 (Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_38 (Walk.cons e38_40 (Walk.cons e40_1 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e41_42 (Walk.cons e42_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_42 (Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e41_38 (Walk.cons e38_52 (Walk.cons e52_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_38 (Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e41_38 (Walk.cons e38_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_42 (Walk.cons e42_2 (Walk.cons e2_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e41_22 (Walk.cons e22_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e41_22 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e41_22 (Walk.cons e22_23 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e41_22 (Walk.cons e22_24 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_27 (Walk.cons e27_25 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_22 (Walk.cons e22_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e41_22 (Walk.cons e22_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_22 (Walk.cons e22_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e41_38 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e41_42 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e41_48 (Walk.cons e48_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e41_48 (Walk.cons e48_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e41_48 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e41_48 (Walk.cons e48_49 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_48 (Walk.cons e48_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e41_42 (Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e41_38 (Walk.cons e38_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e41_38 (Walk.cons e38_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row42 (y : State) (gy : Good 1 y) : Within 1 s42 y := by
  apply vertexCases (P := fun z => Within 1 s42 z) gy
  · exact ⟨2,(Walk.cons e42_2 (Walk.cons e2_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e42_2 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e42_2 (Walk.cons e2_3 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_2 (Walk.cons e2_17 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e42_23 (Walk.cons e23_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_23 (Walk.cons e23_22 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e42_23 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e42_23 (Walk.cons e23_24 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.cons e27_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.cons e19_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_22 (Walk.cons e22_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_24 (Walk.cons e24_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.cons e35_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.cons e35_34 (Walk.cons e34_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e42_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.cons e21_33 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_23 (Walk.cons e23_35 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e42_36 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e42_39 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e42_41 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_49 (Walk.cons e49_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_49 (Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_49 (Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e42_39 (Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_49 (Walk.cons e49_48 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e42_49 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e42_36 (Walk.cons e36_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_36 (Walk.cons e36_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e42_39 (Walk.cons e39_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e42_39 (Walk.cons e39_53 (Walk.nil _))),by decide⟩
private theorem row43 (y : State) (gy : Good 1 y) : Within 1 s43 y := by
  apply vertexCases (P := fun z => Within 1 s43 z) gy
  · exact ⟨4,(Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e43_46 (Walk.cons e46_6 (Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_45 (Walk.cons e45_5 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_46 (Walk.cons e46_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_50 (Walk.cons e50_51 (Walk.cons e51_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_45 (Walk.cons e45_5 (Walk.cons e5_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_50 (Walk.cons e50_52 (Walk.cons e52_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_50 (Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e43_50 (Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_16 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_50 (Walk.cons e50_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e43_44 (Walk.cons e44_36 (Walk.cons e36_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_26 (Walk.cons e26_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_20 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_25 (Walk.cons e25_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_27 (Walk.cons e27_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_25 (Walk.cons e25_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e43_25 (Walk.cons e25_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e43_25 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e43_25 (Walk.cons e25_26 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_25 (Walk.cons e25_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_32 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_32 (Walk.cons e32_33 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_34 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e43_25 (Walk.cons e25_29 (Walk.cons e29_34 (Walk.cons e34_35 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e43_44 (Walk.cons e44_36 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_46 (Walk.cons e46_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e43_46 (Walk.cons e46_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_48 (Walk.cons e48_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e43_44 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e43_45 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e43_46 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e43_46 (Walk.cons e46_47 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e43_48 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e43_48 (Walk.cons e48_49 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e43_50 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e43_50 (Walk.cons e50_51 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e43_50 (Walk.cons e50_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e43_50 (Walk.cons e50_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row44 (y : State) (gy : Good 1 y) : Within 1 s44 y := by
  apply vertexCases (P := fun z => Within 1 s44 z) gy
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_0 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_2 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_2 (Walk.cons e2_3 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e44_4 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e44_4 (Walk.cons e4_5 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_4 (Walk.cons e4_9 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e44_4 (Walk.cons e4_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.cons e18_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_36 (Walk.cons e36_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e44_45 (Walk.cons e45_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_49 (Walk.cons e49_48 (Walk.cons e48_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e44_45 (Walk.cons e45_26 (Walk.cons e26_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_35 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e44_36 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e44_36 (Walk.cons e36_37 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_36 (Walk.cons e36_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e44_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_36 (Walk.cons e36_42 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e44_43 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e44_45 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e44_49 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e44_51 (Walk.cons e51_50 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e44_51 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e44_51 (Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e44_51 (Walk.cons e51_53 (Walk.nil _))),by decide⟩
private theorem row45 (y : State) (gy : Good 1 y) : Within 1 s45 y := by
  apply vertexCases (P := fun z => Within 1 s45 z) gy
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.cons e1_0 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_7 (Walk.cons e7_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_3 (Walk.cons e3_2 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_5 (Walk.cons e5_4 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e45_5 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_7 (Walk.cons e7_6 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_5 (Walk.cons e5_7 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_13 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.cons e15_14 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.cons e12_15 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_10 (Walk.cons e10_8 (Walk.cons e8_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e45_5 (Walk.cons e5_12 (Walk.cons e12_11 (Walk.cons e11_17 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_18 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.cons e21_20 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_21 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_19 (Walk.cons e19_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_26 (Walk.cons e26_25 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e45_26 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_28 (Walk.cons e28_27 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_26 (Walk.cons e26_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_33 (Walk.cons e33_32 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.cons e29_34 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.cons e30_35 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e45_37 (Walk.cons e37_36 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e45_37 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_38 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e45_37 (Walk.cons e37_40 (Walk.cons e40_39 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e45_37 (Walk.cons e37_40 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e45_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e45_37 (Walk.cons e37_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e45_43 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e45_44 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e45_47 (Walk.cons e47_46 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e45_47 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e45_43 (Walk.cons e43_48 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e45_47 (Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e45_44 (Walk.cons e44_51 (Walk.cons e51_53 (Walk.nil _)))),by decide⟩
private theorem row46 (y : State) (gy : Good 1 y) : Within 1 s46 y := by
  apply vertexCases (P := fun z => Within 1 s46 z) gy
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e46_43 (Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e46_6 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e46_6 (Walk.cons e6_7 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e46_6 (Walk.cons e6_8 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_16 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_6 (Walk.cons e6_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.cons e20_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_38 (Walk.cons e38_20 (Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e46_43 (Walk.cons e43_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_43 (Walk.cons e43_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e46_48 (Walk.cons e48_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_48 (Walk.cons e48_27 (Walk.cons e27_28 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e46_38 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e46_38 (Walk.cons e38_39 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e46_38 (Walk.cons e38_40 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e46_38 (Walk.cons e38_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e46_43 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e46_47 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e46_48 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e46_52 (Walk.cons e52_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e46_52 (Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e46_52 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e46_52 (Walk.cons e52_53 (Walk.nil _))),by decide⟩
private theorem row47 (y : State) (gy : Good 1 y) : Within 1 s47 y := by
  apply vertexCases (P := fun z => Within 1 s47 z) gy
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_1 (Walk.cons e1_0 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_7 (Walk.cons e7_1 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e47_7 (Walk.cons e7_1 (Walk.cons e1_3 (Walk.cons e3_2 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_1 (Walk.cons e1_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_5 (Walk.cons e5_4 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_7 (Walk.cons e7_5 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e47_7 (Walk.cons e7_6 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e47_7 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_10 (Walk.cons e10_8 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_10 (Walk.cons e10_9 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_7 (Walk.cons e7_10 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_12 (Walk.cons e12_11 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_13 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_13 (Walk.cons e13_16 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_19 (Walk.cons e19_18 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_20 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_22 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_24 (Walk.cons e24_23 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_21 (Walk.cons e21_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_45 (Walk.cons e45_26 (Walk.cons e26_25 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_45 (Walk.cons e45_26 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e47_46 (Walk.cons e46_48 (Walk.cons e48_27 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_10 (Walk.cons e10_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e47_45 (Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_29 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e47_45 (Walk.cons e45_26 (Walk.cons e26_31 (Walk.cons e31_30 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_45 (Walk.cons e45_26 (Walk.cons e26_31 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_46 (Walk.cons e46_52 (Walk.cons e52_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_33 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e47_46 (Walk.cons e46_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e47_7 (Walk.cons e7_15 (Walk.cons e15_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_37 (Walk.cons e37_36 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_40 (Walk.cons e40_37 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e47_40 (Walk.cons e40_38 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e47_40 (Walk.cons e40_39 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e47_40 (Walk.nil _)),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_38 (Walk.cons e38_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_39 (Walk.cons e39_42 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_45 (Walk.cons e45_43 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e47_45 (Walk.cons e45_44 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e47_45 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e47_46 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e47_46 (Walk.cons e46_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e47_45 (Walk.cons e45_44 (Walk.cons e44_49 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_45 (Walk.cons e45_43 (Walk.cons e43_50 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e47_45 (Walk.cons e45_44 (Walk.cons e44_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e47_46 (Walk.cons e46_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e47_40 (Walk.cons e40_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row48 (y : State) (gy : Good 1 y) : Within 1 s48 y := by
  apply vertexCases (P := fun z => Within 1 s48 z) gy
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.cons e2_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.cons e7_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_9 (Walk.cons e9_2 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_10 (Walk.cons e10_3 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_9 (Walk.cons e9_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e48_8 (Walk.cons e8_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e48_8 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_8 (Walk.cons e8_9 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e48_8 (Walk.cons e8_10 (Walk.nil _))),by decide⟩
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.cons e16_17 (Walk.cons e17_11 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_10 (Walk.cons e10_5 (Walk.cons e5_12 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_14 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.cons e16_13 (Walk.cons e13_15 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_8 (Walk.cons e8_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.cons e23_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.cons e24_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_20 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_20 (Walk.cons e20_21 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_23 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_22 (Walk.cons e22_24 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e48_27 (Walk.cons e27_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e48_27 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_27 (Walk.cons e27_28 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_30 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_29 (Walk.cons e29_31 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.cons e32_33 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_41 (Walk.cons e41_42 (Walk.cons e42_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_43 (Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e48_41 (Walk.cons e41_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e48_41 (Walk.cons e41_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e48_41 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_41 (Walk.cons e41_42 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e48_43 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_43 (Walk.cons e43_44 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e48_43 (Walk.cons e43_45 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e48_46 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_46 (Walk.cons e46_47 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e48_49 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e48_43 (Walk.cons e43_50 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_43 (Walk.cons e43_50 (Walk.cons e50_51 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e48_46 (Walk.cons e46_52 (Walk.cons e52_53 (Walk.nil _)))),by decide⟩
private theorem row49 (y : State) (gy : Good 1 y) : Within 1 s49 y := by
  apply vertexCases (P := fun z => Within 1 s49 z) gy
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_2 (Walk.cons e2_0 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_9 (Walk.cons e9_2 (Walk.cons e2_0 (Walk.cons e0_1 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e49_9 (Walk.cons e9_2 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_2 (Walk.cons e2_3 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_9 (Walk.cons e9_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_8 (Walk.cons e8_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_10 (Walk.cons e10_7 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_9 (Walk.cons e9_8 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e49_9 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e49_9 (Walk.cons e9_10 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_11 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_11 (Walk.cons e11_12 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_13 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_14 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_18 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_18 (Walk.cons e18_19 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_22 (Walk.cons e22_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_24 (Walk.cons e24_21 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_22 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_23 (Walk.cons e23_24 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_44 (Walk.cons e44_43 (Walk.cons e43_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_44 (Walk.cons e44_45 (Walk.cons e45_26 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_48 (Walk.cons e48_27 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_44 (Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e49_44 (Walk.cons e44_51 (Walk.cons e51_30 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e49_44 (Walk.cons e44_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e49_48 (Walk.cons e48_27 (Walk.cons e27_34 (Walk.cons e34_32 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_14 (Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e49_48 (Walk.cons e48_27 (Walk.cons e27_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_9 (Walk.cons e9_17 (Walk.cons e17_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_42 (Walk.cons e42_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_42 (Walk.cons e42_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_42 (Walk.cons e42_41 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e49_42 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e49_44 (Walk.cons e44_43 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e49_44 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e49_44 (Walk.cons e44_45 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e49_48 (Walk.cons e48_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e49_48 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨3,(Walk.cons e49_44 (Walk.cons e44_51 (Walk.cons e51_50 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e49_44 (Walk.cons e44_51 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e49_48 (Walk.cons e48_46 (Walk.cons e46_52 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e49_42 (Walk.cons e42_39 (Walk.cons e39_53 (Walk.nil _)))),by decide⟩
private theorem row50 (y : State) (gy : Good 1 y) : Within 1 s50 y := by
  apply vertexCases (P := fun z => Within 1 s50 z) gy
  · exact ⟨4,(Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e50_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.cons e24_3 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_44 (Walk.cons e44_4 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_45 (Walk.cons e45_5 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e50_43 (Walk.cons e43_46 (Walk.cons e46_6 (Walk.cons e6_7 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e50_51 (Walk.cons e51_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_31 (Walk.cons e31_12 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e50_52 (Walk.cons e52_13 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_14 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_52 (Walk.cons e52_13 (Walk.cons e13_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_16 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_51 (Walk.cons e51_11 (Walk.cons e11_17 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_31 (Walk.cons e31_19 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e50_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e50_29 (Walk.cons e29_25 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_25 (Walk.cons e25_26 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_25 (Walk.cons e25_27 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e50_29 (Walk.cons e29_25 (Walk.cons e25_27 (Walk.cons e27_28 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e50_29 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e50_29 (Walk.cons e29_30 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e50_29 (Walk.cons e29_31 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e50_29 (Walk.cons e29_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_32 (Walk.cons e32_33 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_29 (Walk.cons e29_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e50_51 (Walk.cons e51_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_45 (Walk.cons e45_37 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e50_52 (Walk.cons e52_38 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_52 (Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_52 (Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_41 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e50_51 (Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e50_43 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e50_43 (Walk.cons e43_44 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e50_43 (Walk.cons e43_45 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e50_43 (Walk.cons e43_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_46 (Walk.cons e46_47 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e50_43 (Walk.cons e43_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e50_51 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e50_52 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e50_52 (Walk.cons e52_53 (Walk.nil _))),by decide⟩
private theorem row51 (y : State) (gy : Good 1 y) : Within 1 s51 y := by
  apply vertexCases (P := fun z => Within 1 s51 z) gy
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_0 (Walk.cons e0_1 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_17 (Walk.cons e17_2 (Walk.cons e2_3 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.cons e5_7 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_11 (Walk.cons e11_4 (Walk.cons e4_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨1,(Walk.cons e51_11 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e51_11 (Walk.cons e11_12 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_13 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_14 (Walk.cons e14_15 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_11 (Walk.cons e11_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_11 (Walk.cons e11_17 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.cons e18_19 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.cons e32_20 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.cons e18_19 (Walk.cons e19_21 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_18 (Walk.cons e18_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.cons e34_27 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e51_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.cons e26_28 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e51_30 (Walk.cons e30_29 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e51_30 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e51_30 (Walk.cons e30_31 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_29 (Walk.cons e29_32 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_31 (Walk.cons e31_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_30 (Walk.cons e30_35 (Walk.cons e35_34 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_30 (Walk.cons e30_35 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e51_36 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e51_36 (Walk.cons e36_37 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_38 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_36 (Walk.cons e36_39 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_36 (Walk.cons e36_39 (Walk.cons e39_40 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_36 (Walk.cons e36_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_36 (Walk.cons e36_42 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e51_44 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e51_44 (Walk.cons e44_43 (Walk.cons e43_46 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_44 (Walk.cons e44_45 (Walk.cons e45_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e51_44 (Walk.cons e44_49 (Walk.cons e49_48 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e51_44 (Walk.cons e44_49 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e51_50 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨2,(Walk.cons e51_53 (Walk.cons e53_52 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e51_53 (Walk.nil _)),by decide⟩
private theorem row52 (y : State) (gy : Good 1 y) : Within 1 s52 y := by
  apply vertexCases (P := fun z => Within 1 s52 z) gy
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_14 (Walk.cons e14_0 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.cons e17_2 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_15 (Walk.cons e15_1 (Walk.cons e1_3 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.cons e6_7 (Walk.cons e7_5 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.cons e6_7 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_9 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_13 (Walk.cons e13_6 (Walk.cons e6_8 (Walk.cons e8_10 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_14 (Walk.cons e14_11 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_15 (Walk.cons e15_12 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e52_13 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e52_13 (Walk.cons e13_14 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_13 (Walk.cons e13_15 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_13 (Walk.cons e13_16 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_13 (Walk.cons e13_16 (Walk.cons e16_17 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.cons e30_18 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.cons e21_19 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.cons e20_21 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_23 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_20 (Walk.cons e20_22 (Walk.cons e22_24 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_25 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_25 (Walk.cons e25_26 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e52_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.cons e27_28 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_30 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_29 (Walk.cons e29_31 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e52_32 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e52_32 (Walk.cons e32_33 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_32 (Walk.cons e32_34 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_32 (Walk.cons e32_34 (Walk.cons e34_35 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_38 (Walk.cons e38_39 (Walk.cons e39_36 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_38 (Walk.cons e38_40 (Walk.cons e40_37 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e52_38 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e52_38 (Walk.cons e38_39 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_38 (Walk.cons e38_40 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_38 (Walk.cons e38_41 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_38 (Walk.cons e38_41 (Walk.cons e41_42 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e52_46 (Walk.cons e46_43 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_44 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e52_46 (Walk.cons e46_43 (Walk.cons e43_45 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e52_46 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e52_46 (Walk.cons e46_47 (Walk.nil _))),by decide⟩
  · exact ⟨2,(Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e52_46 (Walk.cons e46_48 (Walk.cons e48_49 (Walk.nil _)))),by decide⟩
  · exact ⟨1,(Walk.cons e52_50 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e52_50 (Walk.cons e50_51 (Walk.nil _))),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
  · exact ⟨1,(Walk.cons e52_53 (Walk.nil _)),by decide⟩
private theorem row53 (y : State) (gy : Good 1 y) : Within 1 s53 y := by
  apply vertexCases (P := fun z => Within 1 s53 z) gy
  · exact ⟨2,(Walk.cons e53_14 (Walk.cons e14_0 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_0 (Walk.cons e0_1 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_0 (Walk.cons e0_2 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_14 (Walk.cons e14_0 (Walk.cons e0_2 (Walk.cons e2_3 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_14 (Walk.cons e14_11 (Walk.cons e11_4 (Walk.cons e4_5 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_13 (Walk.cons e13_6 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_15 (Walk.cons e15_7 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_8 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_9 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.nil _))))),by decide⟩
  · exact ⟨2,(Walk.cons e53_14 (Walk.cons e14_11 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_11 (Walk.cons e11_12 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_14 (Walk.cons e14_13 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e53_14 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e53_14 (Walk.cons e14_15 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_16 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_39 (Walk.cons e39_36 (Walk.cons e36_18 (Walk.cons e18_19 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_38 (Walk.cons e38_20 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_40 (Walk.cons e40_21 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_22 (Walk.nil _))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_23 (Walk.nil _)))),by decide⟩
  · exact ⟨4,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_23 (Walk.cons e23_24 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.cons e29_25 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.cons e31_26 (Walk.nil _))))),by decide⟩
  · exact ⟨4,(Walk.cons e53_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.cons e34_27 (Walk.nil _))))),by decide⟩
  · exact ⟨5,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_9 (Walk.cons e9_10 (Walk.cons e10_28 (Walk.nil _)))))),by decide⟩
  · exact ⟨3,(Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_29 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_51 (Walk.cons e51_30 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_51 (Walk.cons e51_30 (Walk.cons e30_31 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_52 (Walk.cons e52_32 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_15 (Walk.cons e15_33 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_52 (Walk.cons e52_32 (Walk.cons e32_34 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_14 (Walk.cons e14_17 (Walk.cons e17_35 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_39 (Walk.cons e39_36 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_36 (Walk.cons e36_37 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_39 (Walk.cons e39_38 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e53_39 (Walk.nil _)),by decide⟩
  · exact ⟨2,(Walk.cons e53_39 (Walk.cons e39_40 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_41 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_51 (Walk.cons e51_44 (Walk.cons e44_43 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_51 (Walk.cons e51_44 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_51 (Walk.cons e51_44 (Walk.cons e44_45 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_52 (Walk.cons e52_46 (Walk.nil _))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_40 (Walk.cons e40_47 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_52 (Walk.cons e52_46 (Walk.cons e46_48 (Walk.nil _)))),by decide⟩
  · exact ⟨3,(Walk.cons e53_39 (Walk.cons e39_42 (Walk.cons e42_49 (Walk.nil _)))),by decide⟩
  · exact ⟨2,(Walk.cons e53_51 (Walk.cons e51_50 (Walk.nil _))),by decide⟩
  · exact ⟨1,(Walk.cons e53_51 (Walk.nil _)),by decide⟩
  · exact ⟨1,(Walk.cons e53_52 (Walk.nil _)),by decide⟩
  · exact ⟨0,(Walk.nil _),by decide⟩
theorem upper (x y : State) (gx : Good 1 x) (gy : Good 1 y) : Within 1 x y := by
  apply vertexCases (P := fun z => Within 1 z y) gx
  · exact row0 y gy
  · exact row1 y gy
  · exact row2 y gy
  · exact row3 y gy
  · exact row4 y gy
  · exact row5 y gy
  · exact row6 y gy
  · exact row7 y gy
  · exact row8 y gy
  · exact row9 y gy
  · exact row10 y gy
  · exact row11 y gy
  · exact row12 y gy
  · exact row13 y gy
  · exact row14 y gy
  · exact row15 y gy
  · exact row16 y gy
  · exact row17 y gy
  · exact row18 y gy
  · exact row19 y gy
  · exact row20 y gy
  · exact row21 y gy
  · exact row22 y gy
  · exact row23 y gy
  · exact row24 y gy
  · exact row25 y gy
  · exact row26 y gy
  · exact row27 y gy
  · exact row28 y gy
  · exact row29 y gy
  · exact row30 y gy
  · exact row31 y gy
  · exact row32 y gy
  · exact row33 y gy
  · exact row34 y gy
  · exact row35 y gy
  · exact row36 y gy
  · exact row37 y gy
  · exact row38 y gy
  · exact row39 y gy
  · exact row40 y gy
  · exact row41 y gy
  · exact row42 y gy
  · exact row43 y gy
  · exact row44 y gy
  · exact row45 y gy
  · exact row46 y gy
  · exact row47 y gy
  · exact row48 y gy
  · exact row49 y gy
  · exact row50 y gy
  · exact row51 y gy
  · exact row52 y gy
  · exact row53 y gy
#print axioms upper
end Supertokens.Triangle
