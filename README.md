# Rise & Run

Raise, lower or slope a stretch of existing track, live in game. Track either side of the stretch is ramped to meet it, at one constant grade that spills over into the next segments until it fits the grade limit.

Open it with the trending-up button in the top toolbar.

## Using it
1. **Select by**
   - **Track:** pick a start and an end on one track (click near a joint between segments). With **Include parallel tracks** on, tracks of the same type running alongside (within 30 m) are edited too.
   - **Stations:** pick two stations; every track running between them is edited, including both stations.
   - **Area:** press **Draw** and drag a box on the map; every node (a joint or track end) inside it is set to one height. Good for yards and big junctions. **Only heights (m)** limits it to nodes between two heights, for example from -4 to leave a subway under the yard alone. The box also works when the map is turned or tilted.
2. **Edit**
   - **One height:** the whole stretch goes to one height.
   - **Slope start to end:** a height at each end with a constant slope between. In station mode both stations stay flat at their own end heights. Area always uses one height.
3. Optionally set **Max grade (%)**. The track type's own limit (`maxSlopePercentage`) always applies; your value can only be stricter.
4. Press **Preview**. The stretch is highlighted cyan and the ramps orange; warnings show as red dots and in the panel.
5. Press **Apply**. If there are warnings, Apply stays greyed out until you tick **Apply anyway**. **Undo** reverts the last edit.

The panel grows with its content, up to 900 px or the bottom of the screen. Apply, Undo and the Apply anyway box sit in a footer that is always visible; when the results do not fit, a "More below" marker shows that the list scrolls.

While picking, clicks on the map go to this mod only, so they never draw track or open panels. While drawing a box, the wheel and the other mouse buttons still move the map. Press Esc to cancel a pick or a box.

## How ramps work
Every track leaving the edited stretch gets a ramp. The ramp takes the next segment; if reaching that segment's far end would be steeper than the limit, it takes the next one too, and so on. The whole ramp then gets one constant grade from the new height to the existing height at its far end. Example: 8 m of change with a 3% limit does not fit on a 200 m segment, so the ramp also takes the following 600 m segment, and all 800 m run at 1%.

## Checks
- **Too steep inside the stretch:** refused; change the heights or pick a longer stretch.
- **Junctions and track ends:** a ramp stops at a junction or the end of the track and warns if it is still steeper than the limit there.
- **Stations:** stations that are flat stay flat unless you accept the warning; stations that are already sloped can be re-sloped freely.
- **Area:** track that crosses the box without a node inside it is not changed. The mod does not check clearance where tracks cross, so look over crossings after a big edit.
- **Loops:** track that leaves the stretch and comes back is sloped from one edited point to the other, and warns if that is steeper than the limit.

## Notes
- Heights are in metres, the unit the game stores, even when the game shows feet.
- After an edit the mod refreshes the game: it renews the affected track types so the grade speed limits are worked out again, then hands the track list back to the game so speeds, stations and the simulation update. Nothing is built or charged.
- The game's own Undo does not cover these edits; use the Undo in the panel.
- Tested against Subway Builder 1.8.4.
- The game sizes floating panels itself and offers mods no way to resize them, so the mod sets the height of the panel's box directly. You can still make the panel taller by dragging its edge; it will not shrink below its content. The size shown in the panel header is the game's own number and does not follow these changes.
- `PICK_RADIUS_PX`, `PARALLEL_MAX_M`, `PARALLEL_MAX_ANGLE`, `PARALLEL_SAME_TYPE`, `MAX_RAMP_M`, `PANEL_MAX_HEIGHT` and `BUTTON_ICON` at the top of `index.js` change the pick distance, the parallel track search, the longest ramp, the tallest the panel grows and the button icon.
