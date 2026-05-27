#!/usr/bin/env texlua

-- Script to extract snippets from Isabelle .thy files
-- Searches for (* SNIPPET $name *) ... (* SNIPPETEND *) patterns

local lfs = require("lfs")

-- Configuration
local isabelle_folder = "../isabelle"
local output_folder = "isabelle_snippets"

-- Create output directory if it doesn't exist
local function ensure_directory(path)
    local ok, err, code = lfs.mkdir(path)
    if not ok and code ~= 17 then  -- 17 = already exists
        print("Warning: Could not create directory " .. path .. ": " .. (err or "unknown error"))
    end
end

-- Clean all files in a directory
local function clean_directory(path)
    local attr = lfs.attributes(path)
    if not attr or attr.mode ~= "directory" then
        return  -- Directory doesn't exist, nothing to clean
    end
    
    for file in lfs.dir(path) do
        if file ~= "." and file ~= ".." then
            local filepath = path .. "/" .. file
            local file_attr = lfs.attributes(filepath)
            if file_attr and file_attr.mode == "file" then
                os.remove(filepath)
                print("Removed old snippet: " .. filepath)
            end
        end
    end
end

-- Extract snippets from a file
local function extract_snippets_from_file(filepath)
    local file = io.open(filepath, "r")
    if not file then
        print("Warning: Could not open " .. filepath)
        return
    end
    
    local content = file:read("*all")
    file:close()
    
    -- Pattern to match: (* SNIPPET name *) ... (* SNIPPETEND *)
    -- We need to escape the parentheses and asterisks for Lua patterns
    local snippet_count = 0
    
    for name, snippet_content in content:gmatch("%(%*%s*SNIPPET%s+([%w_%-]+)%s*%*%)(.-)%(%*%s*SNIPPETEND%s*%*%)") do
        snippet_count = snippet_count + 1
        
        -- Trim leading/trailing whitespace from snippet content
        snippet_content = snippet_content:match("^%s*(.-)%s*$")
        
        -- Remove Isabelle antiquotations: \<^...> becomes just the content
        snippet_content = snippet_content:gsub("\\<^([%w_]+)>", "%1")
        
        -- Write to output file
        local output_path = output_folder .. "/" .. name .. ".txt"
        local output_file = io.open(output_path, "w")
        if output_file then
            output_file:write(snippet_content)
            output_file:close()
            print("Extracted snippet '" .. name .. "' from " .. filepath .. " -> " .. output_path)
        else
            print("Error: Could not write to " .. output_path)
        end
    end
    
    return snippet_count
end

-- Traverse directory and find all .thy files
local function process_thy_files(directory)
    local total_snippets = 0
    
    for file in lfs.dir(directory) do
        if file ~= "." and file ~= ".." then
            local filepath = directory .. "/" .. file
            local attr = lfs.attributes(filepath)
            
            if attr and attr.mode == "file" and file:match("%.thy$") then
                print("Processing: " .. filepath)
                local count = extract_snippets_from_file(filepath)
                total_snippets = total_snippets + (count or 0)
            end
        end
    end
    
    return total_snippets
end

-- Main execution
print("=== Extracting Isabelle snippets ===")

-- Ensure output directory exists
ensure_directory(output_folder)

-- Clean old snippets
clean_directory(output_folder)

-- Process all .thy files
local total = process_thy_files(isabelle_folder)

print("=== Extraction complete: " .. total .. " snippet(s) found ===")
